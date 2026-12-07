#!/usr/bin/env python3
# ==============================================================================
# MG5 WORKFLOW - MADGRAPH5_aMC@NLO SIMULATION WORKFLOW AUTOMATION
# Developed by: Oguzhan Kaya
# University: Bolu Abant Izzet Baysal University, Bolu/Turkiye
# ==============================================================================
#
# Interactive (and batch) driver for MadGraph5_aMC@NLO (LO):
#   model & restriction selection -> process definition -> run/model parameters
#   (with sync/grid/list scans) -> Pythia8 + Delphes simulation -> summary,
#   fitting and 1D/2D plotting of cross-section scans.
#
# Usage:
#   python3 mg5_workflow.py                      # interactive menus
#   python3 mg5_workflow.py --preset p.json      # load a preset, then interactive
#   python3 mg5_workflow.py --preset p.json --batch   # run a preset without prompts
#   python3 mg5_workflow.py --plot RUN_DIR       # open the analysis menu for a run
#   python3 mg5_workflow.py --reset              # forget saved paths
# ==============================================================================

__version__ = "2.0.0"
__date__ = "2026-12-08"

import os
import sys
import ast
import csv
import json
import math
import re
import shutil
import subprocess
import time
import itertools
import argparse
import configparser
import traceback
from pathlib import Path

try:
    import readline  # noqa: F401  (enables line editing / history in input())
    RL_START = '\001'
    RL_END = '\002'
except ImportError:
    RL_START = ''
    RL_END = ''

# --- COLORS -------------------------------------------------------------------
_USE_COLOR = sys.stdout.isatty() and os.environ.get('NO_COLOR') is None
COLORS = {
    'RED': '\033[91m', 'YELLOW': '\033[93m', 'GREEN': '\033[92m',
    'CYAN': '\033[96m', 'MAGENTA': '\033[95m', 'RESET': '\033[0m',
    'BLUE': '\033[94m', 'BOLD': '\033[1m', 'DIM': '\033[2m',
}
if not _USE_COLOR:
    COLORS = {k: '' for k in COLORS}
RED, YELLOW, GREEN, CYAN = COLORS['RED'], COLORS['YELLOW'], COLORS['GREEN'], COLORS['CYAN']
MAGENTA, RESET, BLUE, BOLD, DIM = COLORS['MAGENTA'], COLORS['RESET'], COLORS['BLUE'], COLORS['BOLD'], COLORS['DIM']
ANSI_ESCAPE = re.compile(r'\x1B(?:[@-Z\\-_]|\[[0-?]*[ -/]*[@-~])')

# --- CONFIGURATION ------------------------------------------------------------
CONFIG_FILE = Path.home() / '.mg5_workflow.ini'
LEGACY_CONFIG_FILE = Path.home() / '.madgraph_chooser.ini'   # read-only fallback
CONFIG_SECTION = 'Paths'
CONFIG_KEY_MG_PATH = 'last_used_mg_path'
CONFIG_KEY_OUTPUT = 'last_used_output_dir'
CONFIG_KEY_CARD = 'last_used_delphes_card'

SCAN_CHARS = (':', ';', ',')
MAX_SCAN_POINTS = 100000
PRESET_FILE_NAME = 'workflow_preset.json'
STAGING_PREFIX = '.mg5wf_staging_'

# Lines in MadGraph's output that mean a command failed.
MG_ERROR_PATTERNS = re.compile(
    r'interrupted with error|Error detected in|MadGraph5Error|InvalidCmd|Please report this bug|'
    r'zero cross section',
    re.IGNORECASE)


class GoBack(Exception):
    """Raised by smart_input when the user types 'b'."""
    pass


# ==============================================================================
# 1. KNOWLEDGE BASE (CONTEXT HELP & DEFAULTS)
# ==============================================================================

CONTEXT_HELP = {
    'default': "Type a value, 'b' to go back, 'reset' to restore a default, 'kill' to exit.",

    'process': """
    --- HELP: PROCESS DEFINITION ---
    [DESCRIPTION]: The core physics process in MadGraph5 syntax.
    The word 'generate' is added automatically if you leave it out.

    [MODES]:
      > 'd' (Define): Enter Definition Mode to define aliases/multiparticles.
        Example: 'p = g u c d s u~ c~ d~ s~'  ('define' is added automatically)
      > 'a' (Add)   : Add extra processes (add process ...).
      > Direct Entry: Type the process.

    [EXAMPLES]:
      > p p > t t~                    (Top pair production)
      > p p > e+ e- @0                (Drell-Yan, 0 extra jets)
      > g g > h, (h > b b~)           (Higgs production and decay chain)
      > add process p p > t t~ j      (Extra-jet component)

    [NOTE]: NLO processes ([QCD], [QED] ...) need different launch switches and
            are not supported by this LO workflow.
    """,

    'model_select': """
    --- HELP: MODEL SELECTION ---
    [DESCRIPTION]: UFO models found in <MG5>/models (folders with particles.py).
    After choosing a model you may choose a restriction card (restrict_*.dat),
    e.g. sm-no_b_mass. 'default' means plain 'import model <name>'.
    """,

    'restriction': """
    --- HELP: MODEL RESTRICTION ---
    [DESCRIPTION]: Restriction cards remove parameters/couplings that are zero
    (e.g. massless b quark) to speed up generation.
      > default       : import model sm  (uses restrict_default.dat)
      > no_b_mass     : import model sm-no_b_mass
      > full          : import model sm-full (no restriction at all)
    Parameters removed by a restriction cannot be 'set' afterwards.
    """,

    'lpp1': """
    --- HELP: BEAM 1 TYPE (LPP) ---
    [DESCRIPTION]: Particle type of the first incoming beam. Controls PDF usage.

    [VALUES]:
      >  0 : NO PDF. Fixed energy (e+e- / mu+mu- without ISR).
      >  1 : Proton.
      > -1 : Antiproton.
      >  2 : Elastic photon from proton/ion.
      >  3 : Electron (e-) with PDF / ISR structure function.
      > -3 : Positron (e+) with PDF / ISR structure function.
      >  4 : Muon (mu-) with PDF.
      > -4 : Antimuon (mu+) with PDF.
    """,
    'lpp2': """
    --- HELP: BEAM 2 TYPE (LPP) ---
    [DESCRIPTION]: Particle type of the second incoming beam.
    See LPP1 help for value definitions.
    """,
    'ebeam1': """
    --- HELP: BEAM ENERGY ---
    [DESCRIPTION]: Energy of each incoming beam in GeV.
    For symmetric beams sqrt(s) = ebeam1 + ebeam2.

    [EXAMPLES]:
      > 6500  : LHC Run 2 (13 TeV)
      > 6800  : LHC Run 3 (13.6 TeV)
      > 4000  : LHC Run 1 (8 TeV)
      > 125   : ILC-250 / FCC-ee ZH (250 GeV)

    [SCANNING]:
      > 1000:2000:100 : Sync Scan (Start:Stop:Step)
      > 1000;2000;100 : Grid Scan (Outer Loop)
    A beam scan is always applied to BOTH beams (symmetric collider).
    """,

    'pdlabel': """
    --- HELP: PDF SET LABEL ---
    [DESCRIPTION]: Parton Distribution Functions or lepton structure functions.

    [COMMON VALUES]:
      > nn23lo1    : (Default) NNPDF 2.3 LO (= LHAPDF ID 247000).
      > lhapdf     : Use external LHAPDF library. Requires setting 'lhaid'.
      > cteq6l1    : Legacy CTEQ set.
      > none       : No PDF (mandatory if lpp=0).
      > isronlyll  : Electron structure function (LL) for lepton colliders (ISR).
      > eva        : Effective Vector boson Approximation (W/Z/photon radiated
                     from lepton beams, e.g. muon colliders).
    """,
    'lhaid': """
    --- HELP: LHAPDF ID ---
    [DESCRIPTION]: Numerical identifier of the external PDF set.
    Only active if 'pdlabel' is set to 'lhapdf'.

    [EXAMPLES] (checked against LHAPDF pdfsets.index):
      > 247000 : NNPDF23_lo_as_0130_qed   (same as nn23lo1)
      > 230000 : NNPDF23_nlo_as_0119
      > 315000 : NNPDF31_lo_as_0118
      > 303400 : NNPDF31_nlo_as_0118
      > 303600 : NNPDF31_nnlo_as_0118
      > 11000  : CT10nlo
    The set must be installed in LHAPDF (lhapdf install <name>).
    """,
    'scale': """
    --- HELP: FIXED RENORMALIZATION SCALE ---
    [DESCRIPTION]: Manually fixed value for mu_R (GeV).
    Only active if 'fixed_ren_scale' = True.
    """,
    'dynamical_scale_choice': """
    --- HELP: DYNAMIC SCALE ---
    [DESCRIPTION]: Event-by-event definition of mu_R and mu_F (LO, MG5 3.x).

    [VALUES]:
      > -1 : (Default) CKKW-like clustering scale (transverse mass of the
             2->2 system after k_T clustering).
      >  0 : User defined (edit SubProcesses/setscales.f).
      >  1 : Total transverse energy of the event.
      >  2 : Sum of transverse masses (HT).
      >  3 : HT/2 (sum of transverse masses divided by 2).
      >  4 : sqrt(s_hat), partonic centre-of-mass energy.
    """,

    'ptj': """
    --- HELP: MIN JET PT ---
    [DESCRIPTION]: Minimum transverse momentum (pT) for jets.
    Crucial for QCD processes to avoid infrared (soft) divergences.
    A cut of ~20 GeV is standard for LHC analyses.
    """,
    'etaj': """
    --- HELP: MAX JET ETA ---
    [DESCRIPTION]: Maximum absolute pseudorapidity (|eta|) for jets.
      > 5.0 : Forward region (calorimeters up to ~4.9).
      > 2.5 : Central region (tracker coverage).
      > -1  : No cut.
    """,
    'drjj': """
    --- HELP: DELTA R (JET-JET) ---
    [DESCRIPTION]: Minimum separation dR = sqrt(dphi^2 + deta^2).
    Prevents collinear divergences. 0.4 matches the usual anti-kT radius.
    """,
    'ptl': """
    --- HELP: MIN LEPTON PT ---
    [DESCRIPTION]: Minimum pT for charged leptons (e, mu).
    Usually set by trigger thresholds (e.g. 10 or 20 GeV).
    """,
    'etal': """
    --- HELP: MAX LEPTON ETA ---
    [DESCRIPTION]: Maximum pseudorapidity for leptons (usually ~2.5). -1 = no cut.
    """,
    'mmll': """
    --- HELP: INVARIANT MASS (DI-LEPTON) ---
    [DESCRIPTION]: Minimum invariant mass M_ll for same-flavour lepton pairs.
      > 0   : No cut (photon* -> ll diverges at low mass if not regulated).
      > 50  : Removes low-mass resonances (J/Psi, Upsilon).
    """,
    'draa': """
    --- HELP: DELTA R (PHOTON-PHOTON) ---
    [DESCRIPTION]: Isolation cut between two photons. Standard: 0.4
    """,
    'use_syst': """
    --- HELP: SYSTEMATICS ---
    [DESCRIPTION]: Store scale/PDF variation weights in the event file.
      > True  : (MG default) systematics weights are computed. Slower.
      > False : Only the central value. Faster - recommended for scans.
    """,
    'bwcutoff': """
    --- HELP: BREIT-WIGNER CUTOFF ---
    [DESCRIPTION]: Off-shell window for unstable particles:
    Mass +/- (bwcutoff * Width). Default 15.
    """,
    'time_of_flight': """
    --- HELP: TIME OF FLIGHT ---
    [DESCRIPTION]: Threshold (in mm) below which the invariant lifetime is not
    written to the event file. Used for long-lived particles.
      > -1.0 : Default (not written).
      > >0.0 : Distance in mm.
    """,
    'nevents': """
    --- HELP: NUMBER OF EVENTS ---
    [DESCRIPTION]: Unweighted events per run. For a cross-section scan a few
    thousand events are enough; for Simulation this is PER JOB.
    """,
    'n_jobs': """
    --- HELP: NUMBER OF JOBS ---
    [DESCRIPTION]: Simulation mode only. Each job is a separate 'launch' with
    its own seed (seed, seed+1, ...). The Delphes ROOT files are merged at the end.
    """,
    'iseed': """
    --- HELP: SEED ---
    [DESCRIPTION]: Random seed of the first job. Job j uses seed + j - 1.
    """,
    'nb_core': """
    --- HELP: CPU CORES ---
    [DESCRIPTION]: Number of cores MadGraph may use (multicore mode).
    Leave empty to keep the setting in input/mg5_configuration.txt.
    """,
    'madspin': """
    --- HELP: MADSPIN ---
    [DESCRIPTION]: Decay heavy resonances with MadSpin (keeps spin correlations).
    You can give a madspin_card.dat path; empty = MadGraph's default card
    (decays t, W, Z, H as defined there).
    """,
    'delphes_card': """
    --- HELP: DELPHES CARD ---
    [DESCRIPTION]: Detector simulation card. Cards are listed from
    Template/LO/Cards, Template/Common/Cards and Delphes/cards.
    Type 'p' to give the path of any other .tcl file.
    """,
    'run_name': """
    --- HELP: RUN NAME ---
    [DESCRIPTION]: Name of the output folder. Allowed characters: letters,
    digits, '.', '_', '+', '-'. Other characters are replaced by '_'.
    If the folder already exists you will be asked what to do.
    """,

    'parameter_edit': """
    --- HELP: MODEL PARAMETER EDITING & SCANNING ---
    [DESCRIPTION]: Set the numerical value for model parameters.
    Widths also accept 'Auto' (MadGraph computes them).

    [SCANNING SYNTAX] (Scan mode only):
      1. SYNC SCAN (Use ':'):  10:50:10
         -> All ':' parameters change TOGETHER (one inner loop).
            They must have the same number of points.
      2. GRID SCAN (Use ';'):  10;50;10
         -> ';' parameters form an OUTER loop (Cartesian product).
            Good for 2D maps (e.g. Mass vs Coupling).
      3. LIST (Use ','):  1, 5, 10, 20   (also combinable: 10:50:10, 75)
         -> A list behaves like a sync scan.

    If Stop is not reached exactly by the steps, Stop is added as an extra point.
    Type 'reset' to restore the model default.
    """,
}

# --- RUN CARD BLOCKS (key, description, hint). 'scan' in hint = scannable ----
RUN_CARD_BLOCKS = {
    '1. Run Control': [
        ('time_of_flight', 'Time of Flight Threshold [mm]', 'float'),
        ('event_norm', 'Event Normalization', 'sum/average'),
        ('gridpack', 'Gridpack Generation', 'True/False'),
    ],
    '2. Beams & Energy': [
        ('lpp1', 'Beam 1 Type (1=p, -1=p~, 0=lep)', 'int'),
        ('lpp2', 'Beam 2 Type (1=p, -1=p~, 0=lep)', 'int'),
        ('ebeam1', 'Beam 1 Energy [GeV]', 'float/scan'),
        ('ebeam2', 'Beam 2 Energy [GeV]', 'float/scan'),
    ],
    '3. PDF & Scales': [
        ('pdlabel', 'PDF Set Label', 'str'),
        ('lhaid', 'LHAPDF ID Number', 'int'),
        ('fixed_ren_scale', 'Use Fixed Renorm. Scale', 'True/False'),
        ('scale', 'Fixed Renorm. Scale Value', 'float/scan'),
        ('fixed_fact_scale', 'Use Fixed Factoriz. Scale', 'True/False'),
        ('dsqrt_q2fact1', 'Fact. Scale Beam 1', 'float/scan'),
        ('dsqrt_q2fact2', 'Fact. Scale Beam 2', 'float/scan'),
        ('scalefact', 'Scale Factor', 'float/scan'),
        ('dynamical_scale_choice', 'Dynamic Scale Index', 'int'),
    ],
    '4. Cuts: Pt (Transverse Momentum)': [
        ('ptj', 'Min Jet Pt', 'float/scan'),
        ('ptb', 'Min b-Jet Pt', 'float/scan'),
        ('pta', 'Min Photon Pt', 'float/scan'),
        ('ptl', 'Min Lepton Pt', 'float/scan'),
        ('misset', 'Min Missing Et', 'float/scan'),
        ('ptheavy', 'Min Heavy Particle Pt', 'float/scan'),
        ('ptjmax', 'Max Jet Pt (-1=No cut)', 'float/scan'),
        ('ptbmax', 'Max b-Jet Pt', 'float/scan'),
        ('ptamax', 'Max Photon Pt', 'float/scan'),
        ('ptlmax', 'Max Lepton Pt', 'float/scan'),
        ('missetmax', 'Max Missing Et', 'float/scan'),
    ],
    '5. Cuts: Eta (Pseudorapidity)': [
        ('etaj', 'Max Jet |Eta|', 'float/scan'),
        ('etab', 'Max b-Jet |Eta|', 'float/scan'),
        ('etaa', 'Max Photon |Eta|', 'float/scan'),
        ('etal', 'Max Lepton |Eta|', 'float/scan'),
        ('etajmin', 'Min Jet |Eta|', 'float/scan'),
        ('etabmin', 'Min b-Jet |Eta|', 'float/scan'),
        ('etaamin', 'Min Photon |Eta|', 'float/scan'),
        ('etalmin', 'Min Lepton |Eta|', 'float/scan'),
    ],
    '6. Cuts: Delta R (Separation)': [
        ('drjj', 'Min dR (Jet-Jet)', 'float/scan'),
        ('drbb', 'Min dR (b-b)', 'float/scan'),
        ('drll', 'Min dR (Lep-Lep)', 'float/scan'),
        ('draa', 'Min dR (Gam-Gam)', 'float/scan'),
        ('drbj', 'Min dR (b-Jet)', 'float/scan'),
        ('draj', 'Min dR (Gam-Jet)', 'float/scan'),
        ('drjl', 'Min dR (Jet-Lep)', 'float/scan'),
        ('drab', 'Min dR (Gam-b)', 'float/scan'),
        ('drbl', 'Min dR (b-Lep)', 'float/scan'),
        ('dral', 'Min dR (Gam-Lep)', 'float/scan'),
    ],
    '7. Cuts: Invariant Mass': [
        ('mmjj', 'Min Mass (Jet-Jet)', 'float/scan'),
        ('mmbb', 'Min Mass (b-b)', 'float/scan'),
        ('mmaa', 'Min Mass (Gam-Gam)', 'float/scan'),
        ('mmll', 'Min Mass (Lep-Lep)', 'float/scan'),
        ('mmjjmax', 'Max Mass (Jet-Jet)', 'float/scan'),
        ('mmbbmax', 'Max Mass (b-b)', 'float/scan'),
        ('mmaamax', 'Max Mass (Gam-Gam)', 'float/scan'),
        ('mmllmax', 'Max Mass (Lep-Lep)', 'float/scan'),
    ],
    '8. Jet Ordering & HT': [
        ('ptj1min', 'Min Pt (Leading Jet)', 'float/scan'),
        ('ptj2min', 'Min Pt (2nd Jet)', 'float/scan'),
        ('ptj3min', 'Min Pt (3rd Jet)', 'float/scan'),
        ('ptj4min', 'Min Pt (4th Jet)', 'float/scan'),
        ('htjmin', 'Min HT (Sum Jet Pt)', 'float/scan'),
        ('ht2min', 'Min HT (2 Leading Jets)', 'float/scan'),
        ('ht3min', 'Min HT (3 Leading Jets)', 'float/scan'),
        ('ht4min', 'Min HT (4 Leading Jets)', 'float/scan'),
    ],
    '9. Systematics & Decays': [
        ('use_syst', 'Enable Systematics', 'True/False'),
        ('bwcutoff', 'Breit-Wigner Cutoff', 'float/scan'),
        ('cut_decays', 'Cut Decay Products', 'True/False'),
        ('auto_ptj_mjj', 'Auto Cuts for QCUT', 'True/False'),
    ],
}
RUN_PARAM_HINTS = {k: hint for block in RUN_CARD_BLOCKS.values() for k, _, hint in block}

# Static fallback = MadGraph 3.5.x RunCardLO defaults (used only if MadGraph's
# own python module cannot be imported). The real defaults are read at runtime.
FULL_DEFAULT_RUN_PARAMS = {
    'nevents': '10000', 'iseed': '0', 'run_tag': 'tag_1',
    'lpp1': '1', 'lpp2': '1', 'ebeam1': '6500.0', 'ebeam2': '6500.0',
    'pdlabel': 'nn23lo1', 'lhaid': '230000',
    'fixed_ren_scale': 'False', 'scale': '91.188', 'fixed_fact_scale': 'False',
    'dsqrt_q2fact1': '91.188', 'dsqrt_q2fact2': '91.188', 'scalefact': '1.0',
    'dynamical_scale_choice': '-1',
    'ptj': '20.0', 'ptb': '0.0', 'pta': '10.0', 'ptl': '10.0', 'misset': '0.0', 'ptheavy': '0.0',
    'ptjmax': '-1.0', 'ptbmax': '-1.0', 'ptamax': '-1.0', 'ptlmax': '-1.0', 'missetmax': '-1.0',
    'etaj': '5.0', 'etab': '-1.0', 'etaa': '2.5', 'etal': '2.5',
    'etajmin': '0.0', 'etabmin': '0.0', 'etaamin': '0.0', 'etalmin': '0.0',
    'drjj': '0.4', 'drbb': '0.0', 'drll': '0.4', 'draa': '0.4', 'drbj': '0.0', 'draj': '0.4',
    'drjl': '0.4', 'drab': '0.0', 'drbl': '0.0', 'dral': '0.4',
    'mmjj': '0.0', 'mmbb': '0.0', 'mmaa': '0.0', 'mmll': '0.0',
    'mmjjmax': '-1.0', 'mmbbmax': '-1.0', 'mmaamax': '-1.0', 'mmllmax': '-1.0',
    'ptj1min': '0.0', 'ptj2min': '0.0', 'ptj3min': '0.0', 'ptj4min': '0.0',
    'htjmin': '0.0', 'ht2min': '0.0', 'ht3min': '0.0', 'ht4min': '0.0',
    'use_syst': 'True', 'bwcutoff': '15.0', 'cut_decays': 'False', 'auto_ptj_mjj': 'True',
    'time_of_flight': '-1.0', 'event_norm': 'average', 'gridpack': 'False',
}

# Run parameters handled separately in the command builder.
SPECIAL_RUN_KEYS = ('ebeam1', 'ebeam2', 'nevents', 'iseed', 'run_tag')

_MG_DEFAULT_CACHE = {}


def get_run_defaults(mg_root):
    """Real MadGraph RunCardLO defaults (as strings); static table as fallback."""
    if mg_root is None:
        return dict(FULL_DEFAULT_RUN_PARAMS)
    key = str(mg_root)
    if key in _MG_DEFAULT_CACHE:
        return _MG_DEFAULT_CACHE[key]
    defaults = dict(FULL_DEFAULT_RUN_PARAMS)
    try:
        import logging
        sys.path.insert(0, key)
        prev_disable = logging.root.manager.disable
        logging.disable(logging.CRITICAL)
        try:
            from madgraph.various import banner  # type: ignore
            rc = banner.RunCardLO()
            for k in list(defaults.keys()):
                if k in rc:
                    defaults[k] = str(rc[k])
        finally:
            logging.disable(prev_disable)
            if sys.path and sys.path[0] == key:
                sys.path.pop(0)
    except Exception:
        pass
    _MG_DEFAULT_CACHE[key] = defaults
    return defaults


# ==============================================================================
# 2. UTILITY & SCANNING ENGINE
# ==============================================================================

def print_status(message, stage_color=CYAN):
    print(f"\n{stage_color}[STATUS] {message}{RESET}", flush=True)


def warn(msg):
    print(f"{YELLOW}[WARN] {msg}{RESET}")


def error(msg):
    print(f"{RED}[ERROR] {msg}{RESET}")


def info(msg):
    print(f"{CYAN}[INFO] {msg}{RESET}")


def print_help_message(key):
    help_text = CONTEXT_HELP.get(key) if key else None
    if not help_text and key:
        fallbacks = [('ebeam', 'ebeam1'), ('lpp', 'lpp1'), ('mm', 'mmll'), ('pdlabel', 'pdlabel'),
                     ('dr', 'drjj'), ('eta', 'etaj'), ('pt', 'ptj'), ('ht', 'ptj'),
                     ('scale', 'scale')]
        for frag, target in fallbacks:
            if frag in key:
                help_text = CONTEXT_HELP[target]
                break
    if not help_text:
        help_text = CONTEXT_HELP['default']

    clean_text = "\n".join(line.strip() for line in help_text.strip().split('\n'))
    print(f"\n{BLUE}{'=' * 60}")
    print("      PHYSICS REFERENCE SYSTEM")
    print(f"{'=' * 60}{RESET}")
    print(f"{BLUE}{clean_text}{RESET}")
    print(f"{BLUE}{'=' * 60}{RESET}\n")


def print_input_guide(allow_scan=True):
    print(f"\n{YELLOW}[INPUT FORMATS]{RESET}")
    print(f"  > {GREEN}Single Value{RESET} : 125.0")
    if allow_scan:
        print(f"  > {MAGENTA}Sync Scan{RESET}    : 100:200:10  {BLUE}(Start:Stop:Step - Inner){RESET}")
        print(f"  > {CYAN}Grid Scan{RESET}    : 100;200;10  {BLUE}(Start;Stop;Step - Outer){RESET}")
        print(f"  > {BOLD}Fine/List{RESET}    : 10, 20, 50")
    print(f"  > {DIM}reset{RESET}        : restore default")


def smart_input(prompt, context_key=None, valid_range=None, default=None, hint_text=None):
    """
    Enhanced input: handles 'kill', 'b', 'help', defaults and validation.
    A default is only returned if it is itself valid.
    """
    def _valid(value):
        if valid_range is None:
            return True
        if isinstance(valid_range, range):
            return value.isdigit() and int(value) in valid_range
        return value in valid_range

    while True:
        display_str = f"{prompt}"
        if hint_text:
            display_str += f" {RL_START}{YELLOW}{RL_END}[{hint_text}]{RL_START}{RESET}{RL_END}"
        if default is not None and str(default) != '':
            display_str += f" {RL_START}{MAGENTA}{RL_END}[Def: {default}]{RL_START}{RESET}{RL_END}"
        if context_key:
            display_str += f" {RL_START}{BLUE}{RL_END}(Type 'help'){RL_START}{RESET}{RL_END}"
        display_str += ": "

        try:
            user_in = input(display_str).strip()
        except EOFError:
            print(f"\n{RED}{BOLD}>>> INPUT CLOSED (EOF). EXITING...{RESET}")
            sys.exit(0)

        low = user_in.lower()
        if low in ('kill', 'exit', 'quit'):
            print(f"\n{RED}{BOLD}>>> KILLED BY USER. EXITING...{RESET}")
            sys.exit(0)
        if low == 'b':
            print(f"{YELLOW}   < Going Back...{RESET}")
            raise GoBack()
        if low in ('help', '?', 'info'):
            print_help_message(context_key if context_key else 'default')
            continue
        if not user_in:
            if default is None:
                continue
            user_in = str(default)
            if user_in == '':
                return ''
        if not _valid(user_in):
            print(f"{RED}Invalid input.{RESET}")
            continue
        return user_in


def ask_yes_no(prompt, default='y'):
    ans = smart_input(f"{prompt} (y/n)", valid_range=['y', 'n', 'Y', 'N', 'yes', 'no'], default=default)
    return ans.lower().startswith('y')


def clean_float(value, threshold=None, precision=12):
    """Round away floating point noise; values below threshold become exactly 0."""
    if value == 0.0:
        return 0.0
    safe_thresh = threshold if threshold is not None else 1e-20
    if abs(value) < safe_thresh:
        return 0.0
    return float(f"{value:.{precision}g}")


def is_scan_value(val):
    return isinstance(val, str) and any(c in val for c in SCAN_CHARS)


def parse_scan_input(input_str, delimiter=':'):
    """
    Parse a scan string.  ',' separates tokens; a token is either a number or
    Start<d>Stop<d>Step with <d> = delimiter.
    Returns (points, exponent, step, errors, warnings).
    """
    errors, warnings = [], []
    if not input_str:
        return [], None, None, ['empty value'], warnings
    all_points = set()
    target_exponent = None
    detected_step = None

    exponent_match = re.search(r'e([+-]?\d+)', input_str, re.IGNORECASE)
    if exponent_match:
        target_exponent = int(exponent_match.group(1))

    other_del = ';' if delimiter == ':' else ':'
    for token in input_str.split(','):
        r = token.strip()
        if not r:
            continue
        if other_del in r:
            errors.append(f"'{r}': ':' and ';' cannot be mixed in one value")
            continue
        if delimiter in r:
            parts = r.split(delimiter)
            if len(parts) != 3:
                errors.append(f"'{r}': expected Start{delimiter}Stop{delimiter}Step")
                continue
            try:
                start, stop, step = map(float, parts)
            except ValueError:
                errors.append(f"'{r}': not a number")
                continue
            step = abs(step)
            if step == 0:
                if start == stop:
                    all_points.add(clean_float(start, threshold=1e-15))
                else:
                    errors.append(f"'{r}': step is 0")
                continue
            detected_step = step
            low, high = min(start, stop), max(start, stop)
            thr = step * 1e-5
            n_steps = int(math.floor((high - low) / step + 1e-6))
            if n_steps + 1 > MAX_SCAN_POINTS:
                errors.append(f"'{r}': {n_steps + 1} points (limit {MAX_SCAN_POINTS})")
                continue
            for i in range(n_steps + 1):
                all_points.add(clean_float(low + i * step, threshold=thr))
            if abs((high - low) - n_steps * step) > thr:
                all_points.add(clean_float(high, threshold=thr))
                warnings.append(f"'{r}': stop {high:g} is not on the step grid, added as an extra point")
        else:
            try:
                all_points.add(clean_float(float(r), threshold=1e-15))
            except ValueError:
                errors.append(f"'{r}': not a number")

    if not all_points and not errors:
        errors.append('no points')
    return sorted(all_points), target_exponent, detected_step, errors, warnings


def analyze_input_type(val_str):
    """Returns (kind, points, exponent, step, errors, warnings); kind in single/scan/grid_outer."""
    if not isinstance(val_str, str):
        return 'single', [val_str], None, None, [], []
    if ';' in val_str:
        pts, exp, step, errs, warns = parse_scan_input(val_str, delimiter=';')
        return 'grid_outer', pts, exp, step, errs, warns
    if ':' in val_str or ',' in val_str:
        pts, exp, step, errs, warns = parse_scan_input(val_str, delimiter=':')
        return 'scan', pts, exp, step, errs, warns
    try:
        return 'single', [float(val_str)], None, None, [], []
    except ValueError:
        return 'single', [val_str], None, None, [], []


def format_value_for_name(val, step):
    if val == 0.0:
        return "0"
    if step and step > 0:
        ratio = val / step
        if abs(ratio - round(ratio)) < 1e-6:
            val = round(ratio) * step
    return f"{val:.12g}"


def validate_value(key, val, allow_scan, is_model_param):
    """
    Validate a user value for a run or model parameter.
    Returns (ok, messages).  Prints nothing itself.
    """
    msgs = []
    if is_scan_value(val):
        if not allow_scan:
            return False, [f"Scans are not allowed for '{key}' here (Scan mode + numeric parameters only)."]
        kind, pts, _, _, errs, warns = analyze_input_type(val)
        if errs:
            return False, errs
        msgs.extend(warns)
        loop = 'GRID (outer loop)' if kind == 'grid_outer' else 'SYNC (inner loop)'
        preview = ", ".join(f"{p:g}" for p in pts[:6]) + (" ..." if len(pts) > 6 else "")
        msgs.append(f"{loop}: {len(pts)} points -> {preview}")
        return True, msgs
    try:
        float(val)
        return True, msgs
    except ValueError:
        pass
    if is_model_param:
        if val.lower() == 'auto':
            return True, msgs
        return False, [f"'{val}' is not a number (only numbers or 'Auto' for widths)."]
    hint = RUN_PARAM_HINTS.get(key, 'str')
    if 'float' in hint or hint == 'int':
        return False, [f"'{val}' is not a number."]
    return True, msgs


def sanitize_name(name):
    name = name.strip().replace(' ', '_')
    return re.sub(r'[^A-Za-z0-9._+\-]', '_', name)


# --- CONFIG FILE --------------------------------------------------------------

def _read_config():
    config = configparser.ConfigParser()
    for f in (LEGACY_CONFIG_FILE, CONFIG_FILE):   # new file overrides legacy one
        if f.exists():
            try:
                config.read(f)
            except configparser.Error:
                pass
    return config


def save_config_value(key, value):
    config = configparser.ConfigParser()
    if CONFIG_FILE.exists():
        try:
            config.read(CONFIG_FILE)
        except configparser.Error:
            pass
    if CONFIG_SECTION not in config:
        config.add_section(CONFIG_SECTION)
    config[CONFIG_SECTION][key] = str(value)
    try:
        with open(CONFIG_FILE, 'w') as f:
            config.write(f)
    except OSError as e:
        warn(f"Could not save settings to {CONFIG_FILE}: {e}")


def load_config_value(key):
    config = _read_config()
    if CONFIG_SECTION in config and key in config[CONFIG_SECTION]:
        return config[CONFIG_SECTION][key]
    return None


def load_config_path(key):
    v = load_config_value(key)
    return Path(v) if v else None


def clear_saved_config():
    if CONFIG_FILE.exists():
        os.remove(CONFIG_FILE)
        print(f"{GREEN}Removed {CONFIG_FILE}{RESET}")
    else:
        print("Nothing to reset.")
    sys.exit(0)


def parse_arguments():
    parser = argparse.ArgumentParser(description="MG5 Workflow - MadGraph5_aMC@NLO automation")
    parser.add_argument('--reset', action='store_true', help="Forget saved paths")
    parser.add_argument('--preset', type=str, help="Load a preset JSON file")
    parser.add_argument('--batch', action='store_true', help="With --preset: run without any prompt")
    parser.add_argument('--plot', type=str, help="Open the analysis menu for an existing run folder")
    parser.add_argument('--ini', type=str, help="Use another settings file instead of ~/.mg5_workflow.ini")
    parser.add_argument('--version', action='version', version=f"MG5 Workflow {__version__}")
    return parser.parse_args()


# --- DISPLAY ------------------------------------------------------------------

def print_list_in_columns(items, values_dict, defaults_ref=None, num_cols=2):
    """items: list of dicts (model params) or (key, desc, hint) tuples (run params)."""
    n_items = len(items)
    prepared_rows = []
    max_width = 0

    for idx in range(n_items):
        if isinstance(items[idx], dict):
            key = items[idx]['name']
            orig_default = items[idx].get('value', '?')
            desc = f"({items[idx].get('lhablock', '')})"
        else:
            key, desc = items[idx][0], items[idx][1]
            orig_default = defaults_ref.get(key, '?') if defaults_ref else '?'
        edited = key in values_dict
        val_str = str(values_dict.get(key, orig_default))
        if is_scan_value(val_str):
            color = YELLOW
        elif edited:
            color = GREEN
        else:
            color = DIM
        mark = '*' if edited else ' '
        val_display = f"[{val_str}]"
        raw_label = f"{idx + 1:>2}){mark}{key:<12} {val_display} | {desc}"
        max_width = max(max_width, len(raw_label))
        prepared_rows.append(f"{idx + 1:>2}){mark}{key:<12} {color}{val_display}{RESET} | {desc}")

    col_width = max_width + 4
    if col_width > 65:
        num_cols = 1
    n_rows = math.ceil(n_items / num_cols) if n_items else 0
    for r in range(n_rows):
        row_str = ""
        for c in range(num_cols):
            idx = c * n_rows + r
            if idx < n_items:
                s = prepared_rows[idx]
                if num_cols == 1:
                    row_str += s
                else:
                    padding = max(2, col_width - len(ANSI_ESCAPE.sub('', s)))
                    row_str += s + " " * padding
        print(row_str)
    print(f"{DIM}  (* = edited by you, others = MadGraph default){RESET}")


# ==============================================================================
# 3. MADGRAPH INSTALLATION, MODELS, CARDS
# ==============================================================================

def is_mg_root(path):
    return path is not None and (Path(path) / 'bin' / 'mg5_aMC').exists() and (Path(path) / 'models').is_dir()


def scan_for_mg5_installations():
    print(f"{YELLOW}[INFO] Scanning home directory for MadGraph (may take a while)...{RESET}")
    found_roots = set()
    try:
        for path in Path.home().rglob("mg5_aMC"):
            if path.is_file() and os.access(path, os.X_OK) and path.parent.name == 'bin':
                mg_root = path.parent.parent
                if (mg_root / 'models').exists():
                    found_roots.add(mg_root)
    except (PermissionError, OSError):
        pass
    return sorted(found_roots)


def list_models(mg_root):
    models_dir = Path(mg_root) / 'models'
    return sorted(d.name for d in models_dir.iterdir() if d.is_dir() and (d / 'particles.py').exists())


def list_restrictions(model_dir):
    names = []
    for f in sorted(Path(model_dir).glob('restrict_*.dat')):
        n = f.stem[len('restrict_'):]
        if n != 'default':
            names.append(n)
    return names


def load_parameters_dynamically(model_path):
    """Read EXTERNAL parameters of a UFO model from parameters.py (via ast, no exec)."""
    parameters_file = Path(model_path) / 'parameters.py'
    params = []
    if not parameters_file.exists():
        return params
    try:
        tree = ast.parse(parameters_file.read_text())
    except (SyntaxError, ValueError, OSError) as e:
        warn(f"Could not parse {parameters_file}: {e}")
        return params

    for node in tree.body:
        if not (isinstance(node, ast.Assign) and isinstance(node.value, ast.Call)):
            continue
        func = node.value.func
        fname = func.id if isinstance(func, ast.Name) else getattr(func, 'attr', '')
        if fname != 'Parameter':
            continue
        p = {}
        for kw in node.value.keywords:
            try:
                p[kw.arg] = ast.literal_eval(kw.value)
            except (ValueError, SyntaxError):
                p[kw.arg] = None
        if p.get('nature') != 'external' or not p.get('name'):
            continue
        val = p.get('value')
        p['value'] = f"{val:g}" if isinstance(val, float) else str(val)
        p['lhablock'] = str(p.get('lhablock') or 'DEFAULT').upper()
        params.append(p)
    return params


def list_delphes_cards(mg_root):
    """name -> Path. Template/LO/Cards first (user-modified cards usually live there)."""
    mg_root = Path(mg_root)
    cards = {}
    for d in (mg_root / 'Template' / 'LO' / 'Cards', mg_root / 'Template' / 'Common' / 'Cards',
              mg_root / 'Delphes' / 'cards'):
        if d.is_dir():
            for f in sorted(d.glob('*.tcl')):
                cards.setdefault(f.name, f)
    # Only cards that look like full detector cards (have an ExecutionPath).
    full = {}
    for name, f in cards.items():
        try:
            if 'ExecutionPath' in f.read_text(errors='ignore'):
                full[name] = f
        except OSError:
            pass
    return dict(sorted(full.items()))


def check_simulation_tools(mg_root):
    mg_root = Path(mg_root)
    problems = []
    if not (mg_root / 'Delphes' / 'DelphesHepMC2').exists() and not (mg_root / 'Delphes' / 'DelphesHepMC3').exists():
        problems.append("Delphes does not seem to be compiled in <MG5>/Delphes (install Delphes in MG5).")
    if not (mg_root / 'HEPTools' / 'MG5aMC_PY8_interface').exists():
        problems.append("Pythia8 interface not found in <MG5>/HEPTools (install pythia8 in MG5).")
    return problems


# ==============================================================================
# 4. INTERACTIVE STEPS
# ==============================================================================

def get_output_directory_from_user():
    saved_dir = load_config_path(CONFIG_KEY_OUTPUT)
    default_dir = Path(os.getcwd()) / "MG_RUNS"
    print(f"\n{BOLD}[{'=' * 5} OUTPUT DIRECTORY {'=' * 5}]{RESET}")
    if saved_dir and saved_dir.is_dir():
        print(f"Last Used: {CYAN}{saved_dir}{RESET}")
        if ask_yes_no("Use this directory?", default='y'):
            return saved_dir.resolve()
    while True:
        new_path_str = smart_input("Enter BASE directory path", default=str(default_dir))
        final_path = Path(new_path_str).expanduser()
        if not final_path.exists():
            try:
                final_path.mkdir(parents=True, exist_ok=True)
                print(f"{GREEN}Created: {final_path}{RESET}")
            except OSError as e:
                error(str(e))
                continue
        save_config_value(CONFIG_KEY_OUTPUT, final_path.resolve())
        return final_path.resolve()


def normalize_process_line(line):
    s = line.strip()
    low = s.lower()
    if low.startswith(('generate ', 'add process ', 'import ', 'define ', 'set ')):
        return s
    return f"generate {s}"


def normalize_define(line):
    s = line.strip()
    return s if s.lower().startswith('define ') else f"define {s}"


def normalize_add_process(line):
    s = line.strip()
    if s.lower().startswith('add process '):
        s = s[len('add process '):].strip()
    return s


def is_nlo_process(line):
    m = re.search(r'\[(.*?)\]', line)
    if not m:
        return False
    inside = m.group(1).lower()
    return not inside.startswith('noborn') and not inside.startswith('loonly') and not inside.startswith('sqrvirt')


def get_process_definition_from_user(state):
    defs = list(state.get('defs') or [])
    added_procs = list(state.get('added') or [])

    print(f"\n{BOLD}[{'=' * 5} PROCESS DEFINITION {'=' * 5}]{RESET}")
    print(f"{YELLOW}EXAMPLES:  p p > t t~  |  p p > e+ e- @0   ('generate' is added automatically){RESET}")
    if state.get('process'):
        print(f"Previous process: {CYAN}{state['process']}{RESET} (press Enter to keep it)")

    while True:
        if defs:
            print(f"{YELLOW}--- Defined Aliases ---{RESET}")
            for d in defs:
                print(f"  > {d}")
        if added_procs:
            print(f"{GREEN}--- Added Processes ---{RESET}")
            for a in added_procs:
                print(f"  > add process {a}")
        print(f"{YELLOW}-----------------------{RESET}")
        print(f"{BOLD}Enter Process String{RESET} [MG5 Syntax]")
        print(f"{BOLD}d){RESET} Define Alias (e.g. p = g u ...)")
        print(f"{BOLD}a){RESET} Add Process (e.g. p p > t t~ j)")
        print(f"{BOLD}c){RESET} Clear aliases and added processes")

        u_in = smart_input("Input", context_key='process', default=state.get('process') or None)
        if not u_in:
            continue

        if u_in.lower() == 'd':
            print(f"\n{CYAN}[DEFINITION MODE]{RESET} Type 'b' to finish.")
            while True:
                try:
                    d = smart_input(f"{BOLD}    (define) >{RESET}")
                    if d:
                        defs.append(normalize_define(d))
                except GoBack:
                    break
        elif u_in.lower() == 'a':
            print(f"\n{CYAN}[ADD PROCESS MODE]{RESET} Type 'b' to finish.")
            while True:
                try:
                    ap = smart_input(f"{BOLD}    (add process) >{RESET}")
                    if ap:
                        added_procs.append(normalize_add_process(ap))
                except GoBack:
                    break
        elif u_in.lower() == 'c':
            defs, added_procs = [], []
        else:
            proc = normalize_process_line(u_in)
            print(f"\n{BLUE}--- FINAL PROCESS CHECK ---{RESET}")
            for d in defs:
                print(f"  {d}")
            print(f"Main: {proc}")
            for ap in added_procs:
                print(f" + add process {ap}")
            if any(is_nlo_process(x) for x in [proc] + added_procs):
                warn("This looks like an NLO process ([QCD]/[QED]...). This workflow drives LO "
                     "'launch' switches (shower/detector/analysis) which differ for aMC@NLO.")
                warn("The run will probably fail. Use 'Generate input only' and edit it, or the NLO script.")
            if ask_yes_no("Confirm?", default='y'):
                return proc, defs, added_procs


def choose_mg_root(saved=None):
    path = Path(saved) if saved else load_config_path(CONFIG_KEY_MG_PATH)
    if path and is_mg_root(path):
        print(f"\n{BOLD}[{'=' * 5} MADGRAPH INSTALLATION {'=' * 5}]{RESET}")
        print(f"Found: {CYAN}{path}{RESET}")
        if ask_yes_no("Use this?", default='y'):
            return path
    print(f"\n{BOLD}[{'=' * 5} LOCATE MADGRAPH {'=' * 5}]{RESET}")
    print(f"  1) {GREEN}Auto Scan{RESET} (Scans Home Directory)")
    print(f"  2) {MAGENTA}Manual Entry{RESET}")
    sel = smart_input("Choice", valid_range=['1', '2'], default='1')
    if sel == '1':
        found = scan_for_mg5_installations()
        if found:
            print(f"\n{GREEN}Found Installations:{RESET}")
            for i, p in enumerate(found, 1):
                print(f"  {i}) {p}")
            sel_inst = smart_input("Select", valid_range=range(1, len(found) + 1), default='1')
            path = found[int(sel_inst) - 1]
            save_config_value(CONFIG_KEY_MG_PATH, path)
            return path
        error("No installations found. Please enter the path manually.")
    while True:
        path = Path(smart_input("MG5 root path")).expanduser()
        if is_mg_root(path):
            save_config_value(CONFIG_KEY_MG_PATH, path.resolve())
            return path.resolve()
        print(f"{RED}Invalid path (bin/mg5_aMC or models/ not found).{RESET}")


def get_model_from_user(state):
    """Fills state['mg_root'], state['model_name'], state['restriction']."""
    mg_root = choose_mg_root(state.get('mg_root'))
    models = list_models(mg_root)
    if not models:
        error(f"No UFO models found in {mg_root / 'models'}.")
        raise GoBack()

    print(f"\n{BOLD}[{'=' * 5} MODEL SELECTION {'=' * 5}]{RESET}")
    for i, m in enumerate(models, 1):
        print(f" {i}) {m}")
    def_idx = str(models.index(state['model_name']) + 1) if state.get('model_name') in models else '1'
    idx = int(smart_input("Select Model", valid_range=range(1, len(models) + 1),
                          default=def_idx, context_key='model_select')) - 1
    model_name = models[idx]

    restriction = None
    restrictions = list_restrictions(Path(mg_root) / 'models' / model_name)
    if restrictions:
        options = ['default'] + restrictions + ['full']
        print(f"\n{BOLD}--- RESTRICTION ({model_name}) ---{RESET}")
        for i, r in enumerate(options, 1):
            print(f" {i}) {r}")
        prev = state.get('restriction') if state.get('model_name') == model_name else None
        def_r = str(options.index(prev) + 1) if prev in options else '1'
        r_sel = smart_input("Select Restriction", valid_range=range(1, len(options) + 1),
                            default=def_r, context_key='restriction')
        restriction = options[int(r_sel) - 1]
        if restriction == 'default':
            restriction = None

    model_changed = (state.get('model_name') != model_name or str(state.get('mg_root')) != str(mg_root))
    state['mg_root'] = str(mg_root)
    state['model_name'] = model_name
    state['restriction'] = restriction
    if model_changed and state.get('model_params'):
        info("Model changed: previous model parameter edits were cleared.")
        state['model_params'] = {}
    if model_changed:
        state['delphes_card'] = None


def model_import_name(state):
    return state['model_name'] + (f"-{state['restriction']}" if state.get('restriction') else '')


def edit_value_loop(key, desc, current_val, store, allow_scan, is_model_param, context_key, hint):
    """Ask a value for one parameter; validates and stores into store (dict)."""
    print(f"\nEditing: {CYAN}{key}{RESET} | {desc}")
    print_input_guide(allow_scan)
    while True:
        val = smart_input(f"Enter value for {key}", context_key=context_key,
                          default=current_val, hint_text=hint)
        if val == '':
            continue
        if val.lower() == 'reset':
            store.pop(key, None)
            info(f"{key} restored to default.")
            return None
        ok, msgs = validate_value(key, val, allow_scan, is_model_param)
        for m in msgs:
            (info if ok else error)(m)
        if ok:
            store[key] = val
            return val


def modify_parameters(state):
    """Configuration menu. Returns 'NEXT' or 'BACK'."""
    mg_root = Path(state['mg_root'])
    run_mode = state['run_mode']
    model_dir = mg_root / 'models' / state['model_name']
    model_params = load_parameters_dynamically(model_dir)
    run_defaults = get_run_defaults(mg_root)
    mod = state.setdefault('model_params', {})
    run = state.setdefault('run_params', {})
    scan_ok = (run_mode == 'Scan')

    cards = list_delphes_cards(mg_root) if run_mode == 'Simulation' else {}
    if run_mode == 'Simulation' and not state.get('delphes_card') and cards:
        last = load_config_value(CONFIG_KEY_CARD)
        state['delphes_card'] = str(cards[last]) if last in cards else str(next(iter(cards.values())))

    while True:
        card = state.get('delphes_card')
        card_status = f"{CYAN}{Path(card).name}{RESET}" if card else f"{RED}None (MG default){RESET}"
        print(f"\n{BOLD}[{'=' * 5} CONFIGURATION ({run_mode.upper()}) {'=' * 5}]{RESET}")
        print(f"  Model: {CYAN}{model_import_name(state)}{RESET} | Edited: {len(run)} run, {len(mod)} model params")
        print(f"  1) {MAGENTA}Run Card (Cuts, Beams, PDF){RESET}")
        print(f"  2) {MAGENTA}Model Parameters (Masses, Couplings){RESET}")
        valid_opts = ['0', '1', '2', '9']
        if run_mode == 'Simulation':
            print(f"  3) {MAGENTA}Detector Card (Delphes){RESET} [{card_status}]")
            valid_opts.append('3')
        print(f"  9) {RED}Reset all edits{RESET}")
        print(f"  0) {GREEN}Done / Continue{RESET}")

        try:
            main_choice = smart_input("Select category", valid_range=valid_opts, default='0')
        except GoBack:
            return 'BACK'

        if main_choice == '0':
            scans = [k for k, v in {**mod, **run}.items() if is_scan_value(v)]
            if run_mode == 'Simulation' and scans:
                error(f"Simulation mode cannot scan. Remove the scans first: {', '.join(scans)}")
                continue
            return 'NEXT'

        if main_choice == '9':
            if ask_yes_no("Reset ALL run and model parameter edits?", default='n'):
                mod.clear()
                run.clear()
            continue

        if main_choice == '1':
            block_names = list(RUN_CARD_BLOCKS.keys())
            while True:
                print(f"\n{BOLD}--- RUN CARD BLOCKS ---{RESET}")
                for i, b in enumerate(block_names, 1):
                    n_ed = sum(1 for k, _, _ in RUN_CARD_BLOCKS[b] if k in run)
                    print(f" {i}) {b}" + (f" {GREEN}({n_ed} edited){RESET}" if n_ed else ""))
                print(" 0) Back")
                try:
                    b_choice = smart_input("Select Block", valid_range=range(0, len(block_names) + 1), default='0')
                except GoBack:
                    break
                if b_choice == '0':
                    break
                curr_block_name = block_names[int(b_choice) - 1]
                curr_params_list = RUN_CARD_BLOCKS[curr_block_name]
                while True:
                    print(f"\n{BOLD}--- {curr_block_name.upper()} ---{RESET}")
                    print_list_in_columns(curr_params_list, run, defaults_ref=run_defaults, num_cols=1)
                    print("  0) Back")
                    try:
                        p_choice = smart_input("Select Parameter", valid_range=range(0, len(curr_params_list) + 1), default='0')
                    except GoBack:
                        break
                    if p_choice == '0':
                        break
                    key, desc, hint = curr_params_list[int(p_choice) - 1]
                    current_val = run.get(key, run_defaults.get(key, ''))
                    allow = scan_ok and 'scan' in hint
                    try:
                        val = edit_value_loop(key, desc, current_val, run, allow, False, key,
                                              hint if scan_ok else hint.replace('/scan', ''))
                    except GoBack:
                        continue
                    if key in ('ebeam1', 'ebeam2'):
                        other = 'ebeam2' if key == 'ebeam1' else 'ebeam1'
                        other_val = run.get(other)
                        if val is None:
                            if is_scan_value(other_val):
                                run.pop(other, None)
                                info(f"{other} restored to default as well.")
                        elif is_scan_value(val) or is_scan_value(other_val):
                            run[other] = val
                            info(f"{other} synced automatically ({val}).")

        elif main_choice == '2':
            if not model_params:
                warn("No external parameters found for this model.")
                continue
            grouped = {}
            for p in model_params:
                grouped.setdefault(p['lhablock'], []).append(p)
            blocks = list(grouped.keys())
            while True:
                print(f"\n{BOLD}--- MODEL BLOCKS ---{RESET}")
                for i, b in enumerate(blocks, 1):
                    n_ed = sum(1 for p in grouped[b] if p['name'] in mod)
                    print(f" {i}) {b}" + (f" {GREEN}({n_ed} edited){RESET}" if n_ed else ""))
                print(" 0) Back")
                try:
                    b_choice = smart_input("Select Block", valid_range=range(0, len(blocks) + 1), default='0')
                except GoBack:
                    break
                if b_choice == '0':
                    break
                curr_block = blocks[int(b_choice) - 1]
                params = grouped[curr_block]
                while True:
                    print(f"\n{BOLD}--- {curr_block} ---{RESET}")
                    print_list_in_columns(params, mod, num_cols=2)
                    print(" 0) Back")
                    try:
                        p_choice = smart_input("Select Parameter", valid_range=range(0, len(params) + 1), default='0')
                    except GoBack:
                        break
                    if p_choice == '0':
                        break
                    p = params[int(p_choice) - 1]
                    current_val = mod.get(p['name'], p.get('value', ''))
                    try:
                        edit_value_loop(p['name'], f"Block: {curr_block}", current_val, mod, scan_ok, True,
                                        'parameter_edit', 'float/scan' if scan_ok else 'float')
                    except GoBack:
                        continue

        elif main_choice == '3' and run_mode == 'Simulation':
            names = list(cards.keys())
            while True:
                print(f"\n{BOLD}--- DELPHES CARDS ---{RESET}")
                for i, name in enumerate(names, 1):
                    mark = f" {GREEN}[SELECTED]{RESET}" if card and Path(card).name == name else ""
                    print(f" {i:>2}) {name}{mark}")
                print("  p) Enter a path to another card")
                print("  0) Back")
                try:
                    sel_card = smart_input("Select Card", valid_range=[str(i) for i in range(0, len(names) + 1)] + ['p'],
                                           default='0', context_key='delphes_card')
                except GoBack:
                    break
                if sel_card == '0':
                    break
                if sel_card == 'p':
                    try:
                        pth = Path(smart_input("Card path (.tcl)")).expanduser()
                    except GoBack:
                        continue
                    if pth.is_file():
                        state['delphes_card'] = str(pth.resolve())
                    else:
                        error("File not found.")
                        continue
                else:
                    state['delphes_card'] = str(cards[names[int(sel_card) - 1]])
                    save_config_value(CONFIG_KEY_CARD, names[int(sel_card) - 1])
                card = state['delphes_card']
                break


def get_settings_from_user(state):
    s = state.setdefault('settings', {})
    print(f"\n{BOLD}[SETTINGS]{RESET}")
    label = "Number of Events (PER JOB)" if state['run_mode'] == 'Simulation' else "Number of Events (per scan point)"
    s['nevents'] = int(smart_input(label, default=str(s.get('nevents', 1000)), context_key='nevents',
                                   valid_range=_PositiveInt()))
    if state['run_mode'] == 'Simulation':
        s['n_jobs'] = int(smart_input("Number of Jobs", default=str(s.get('n_jobs', 10)), context_key='n_jobs',
                                      valid_range=_PositiveInt()))
        s['iseed'] = int(smart_input("Seed Number", default=str(s.get('iseed', 1)), context_key='iseed',
                                     valid_range=_PositiveInt()))
    cores = smart_input("CPU cores (empty = MG configuration)", default=str(s.get('nb_core') or ''),
                        context_key='nb_core', valid_range=_PositiveInt(allow_empty=True))
    s['nb_core'] = int(cores) if cores else None
    s['madspin'] = ask_yes_no("Use MadSpin for decays?", default='y' if s.get('madspin') else 'n')
    if s['madspin']:
        while True:
            pth = smart_input("madspin_card.dat path (empty = MG default card)",
                              default=s.get('madspin_card') or '', context_key='madspin')
            if not pth or Path(pth).expanduser().is_file():
                s['madspin_card'] = str(Path(pth).expanduser().resolve()) if pth else None
                break
            error("File not found.")
    else:
        s['madspin_card'] = None


class _PositiveInt:
    """valid_range helper: accepts positive integers (and optionally empty)."""
    def __init__(self, allow_empty=False):
        self.allow_empty = allow_empty

    def __contains__(self, value):
        if value == '' and self.allow_empty:
            return True
        return value.isdigit() and int(value) > 0


def get_run_name_from_user(state):
    """Fills state['output_base'] and state['run_name']; handles existing folders."""
    output_base = get_output_directory_from_user()
    state['output_base'] = str(output_base)
    print(f"\n[{'=' * 5} RUN ID {'=' * 5}]")
    auto = state.get('run_name') or \
        f"{state['model_name']}_{'SCAN' if state['run_mode'] == 'Scan' else 'SIM'}_{time.strftime('%Y%m%d_%H%M%S')}"
    while True:
        raw = smart_input("Run Name", default=auto, context_key='run_name')
        run_name = sanitize_name(raw)
        if run_name != raw.strip():
            info(f"Run name sanitized to: {run_name}")
        out_dir = output_base / run_name
        state['overwrite'] = False
        if out_dir.exists():
            act = _ask_existing_dir(out_dir)
            if act == 'n':
                continue
            if act == 'r':
                run_name = unique_dir(out_dir).name
                info(f"Using: {run_name}")
            else:
                state['overwrite'] = True
        state['run_name'] = run_name
        return


def _ask_existing_dir(out_dir):
    """Returns 'r' (new name), 'o' (overwrite, confirmed) or 'n' (type another name)."""
    while True:
        print(f"{YELLOW}[WARN] '{out_dir}' already exists.{RESET}")
        print(f"  r) Use a new name automatically ({unique_dir(out_dir).name})")
        print(f"  o) {RED}OVERWRITE (deletes the old results!){RESET}")
        print("  n) Type another name")
        act = smart_input("Choice", valid_range=['r', 'o', 'n'], default='r')
        if act != 'o':
            return act
        confirm = smart_input(f"Type the run name '{out_dir.name}' to confirm deletion")
        if confirm == out_dir.name:
            return 'o'
        info("Not confirmed.")


def unique_dir(path):
    path = Path(path)
    if not path.exists():
        return path
    i = 2
    while (path.parent / f"{path.name}_{i}").exists():
        i += 1
    return path.parent / f"{path.name}_{i}"


# ==============================================================================
# 5. COMMAND BUILDER (pure: no prompts, no file writes)
# ==============================================================================

def build_scan_items(model_params, run_params):
    """Collect scanned parameters. Returns (grid_items, sync_items, errors, warnings)."""
    grid_items, sync_items, errors, warnings = [], [], [], []
    e1, e2 = run_params.get('ebeam1'), run_params.get('ebeam2')
    beam_linked = is_scan_value(e1) and is_scan_value(e2) and e1.replace(' ', '') == e2.replace(' ', '')

    for k, v in list(model_params.items()) + list(run_params.items()):
        if not is_scan_value(v):
            continue
        if beam_linked and k == 'ebeam2':
            continue
        kind, pts, exp, step, errs, warns = analyze_input_type(str(v))
        errors.extend(f"{k}: {e}" for e in errs)
        warnings.extend(f"{k}: {w}" for w in warns)
        item = {'name': k, 'points': pts, 'exp': exp, 'step': step,
                'mirror': 'ebeam2' if (beam_linked and k == 'ebeam1') else None}
        (grid_items if kind == 'grid_outer' else sync_items).append(item)
    return grid_items, sync_items, errors, warnings


def _launch_block(state, r_tag, conf, simulation, seed=None):
    s = state['settings']
    mod = state.get('model_params', {})
    run = state.get('run_params', {})
    defaults = get_run_defaults(state.get('mg_root'))
    cmds = [f"launch -n {r_tag}"]
    if simulation:
        cmds += ["shower=Pythia8", "detector=Delphes", "analysis=OFF"]
    else:
        cmds += ["shower=OFF", "detector=OFF", "analysis=OFF"]
    if s.get('madspin'):
        cmds.append("madspin=ON")
    if seed is not None:
        cmds.append(f"set iseed {seed}")
    cmds.append(f"set nevents {s['nevents']}")

    e1 = conf.get('ebeam1', run.get('ebeam1', defaults.get('ebeam1', '6500')))
    e2 = conf.get('ebeam2', run.get('ebeam2', defaults.get('ebeam2', '6500')))
    cmds.append(f"set ebeam1 {e1}")
    cmds.append(f"set ebeam2 {e2}")

    for k, v in mod.items():
        cmds.append(f"set {k} {conf.get(k, v)}")
    for k, v in run.items():
        if k in SPECIAL_RUN_KEYS:
            continue
        cmds.append(f"set {k} {conf.get(k, v)}")

    if simulation and state.get('delphes_card'):
        cmds.append(str(Path(state['delphes_card']).resolve()))
    if s.get('madspin') and s.get('madspin_card'):
        cmds.append(str(Path(s['madspin_card']).resolve()))
    cmds.append("done")
    return cmds


def build_mg_commands(state, out_dir):
    """
    Build the MadGraph command list.
    Returns dict(commands, tracker, errors, warnings).
    tracker: [{'run_name', 'params'}] - params are the values that vary per run.
    """
    errors, warnings = [], []
    out_dir = Path(out_dir)
    run_mode = state['run_mode']
    s = state['settings']
    mod = state.get('model_params', {})
    run = state.get('run_params', {})

    cmds = []
    if s.get('nb_core'):
        cmds.append(f"set nb_core {int(s['nb_core'])}")
    cmds.append(f"import model {model_import_name(state)}")
    cmds.extend(state.get('defs') or [])
    cmds.append(normalize_process_line(state['process']))
    for ap in state.get('added') or []:
        cmds.append(f"add process {normalize_add_process(ap)}")
    cmds.append(f"output {out_dir.resolve()} -f")

    tracker = []
    if run_mode == 'Scan':
        grid_items, sync_items, errs, warns = build_scan_items(mod, run)
        errors += errs
        warnings += warns
        if sync_items:
            lens = [len(p['points']) for p in sync_items]
            if len(set(lens)) > 1:
                detail = ", ".join(f"{p['name']}={len(p['points'])}" for p in sync_items)
                errors.append(f"Sync scan (':' or ',') length mismatch: {detail}. "
                              f"Use ';' for an independent (grid) loop.")
        if errors:
            return {'commands': [], 'tracker': [], 'errors': errors, 'warnings': warnings}

        grid_prod = list(itertools.product(*[p['points'] for p in grid_items])) or [()]
        sync_zip = list(zip(*[p['points'] for p in sync_items])) if sync_items else [()]
        n_vars = sum(2 if p['mirror'] else 1 for p in grid_items + sync_items)
        used_names = set()
        idx = 0
        for g_vals in grid_prod:
            for s_vals in sync_zip:
                idx += 1
                conf, name_parts = {}, []
                for p, v in list(zip(grid_items, g_vals)) + list(zip(sync_items, s_vals)):
                    conf[p['name']] = v
                    v_str = format_value_for_name(v, p['step'])
                    if p['mirror']:
                        conf[p['mirror']] = v
                        name_parts.append(f"{v_str}x{v_str}")
                    elif n_vars > 1:
                        name_parts.append(f"{p['name']}_{v_str}")
                    else:
                        name_parts.append(v_str)
                r_tag = "_".join(name_parts) if name_parts else f"run_{idx:03d}"
                if r_tag in used_names:
                    r_tag = f"{r_tag}_{idx}"
                used_names.add(r_tag)
                tracker.append({'run_name': r_tag, 'params': conf})
                cmds.extend(_launch_block(state, r_tag, conf, simulation=False))

    elif run_mode == 'Simulation':
        scans = [k for k, v in {**mod, **run}.items() if is_scan_value(v)]
        if scans:
            errors.append(f"Simulation mode cannot scan: {', '.join(scans)}")
            return {'commands': [], 'tracker': [], 'errors': errors, 'warnings': warnings}
        defaults = get_run_defaults(state.get('mg_root'))
        e1 = run.get('ebeam1', defaults.get('ebeam1', '6500'))
        e2 = run.get('ebeam2', defaults.get('ebeam2', '6500'))
        for j in range(1, int(s['n_jobs']) + 1):
            seed = int(s['iseed']) + j - 1
            r_tag = f"run_{j}"
            tracker.append({'run_name': r_tag, 'params': {'iseed': seed, 'ebeam1': e1, 'ebeam2': e2, **mod}})
            cmds.extend(_launch_block(state, r_tag, {}, simulation=True, seed=seed))
    else:
        errors.append(f"Unknown run mode {run_mode}")
        return {'commands': [], 'tracker': [], 'errors': errors, 'warnings': warnings}

    cmds.append(f"launch {out_dir.resolve()} -i")
    cmds.append(f"print_results --path={out_dir.resolve()}/results_summary.txt --format=short")
    cmds.append("quit")
    cmds.append("quit")
    return {'commands': cmds, 'tracker': tracker, 'errors': errors, 'warnings': warnings}


def preset_from_state(state):
    keys = ['mg_root', 'model_name', 'restriction', 'defs', 'process', 'added', 'run_mode',
            'model_params', 'run_params', 'delphes_card', 'settings', 'output_base', 'run_name']
    preset = {k: state.get(k) for k in keys}
    preset['workflow_version'] = __version__
    return preset


def state_from_preset(path):
    data = json.loads(Path(path).read_text())
    state = new_state()
    for k, v in data.items():
        if k in state or k in ('output_base', 'run_name'):
            state[k] = v
    state['settings'] = {**new_state()['settings'], **(data.get('settings') or {})}
    state['model_params'] = {k: str(v) for k, v in (data.get('model_params') or {}).items()}
    state['run_params'] = {k: str(v) for k, v in (data.get('run_params') or {}).items()}
    problems = []
    if not is_mg_root(state.get('mg_root')):
        problems.append(f"mg_root '{state.get('mg_root')}' is not a MadGraph installation")
    elif state.get('model_name') not in list_models(state['mg_root']):
        problems.append(f"model '{state.get('model_name')}' not found")
    if not state.get('process'):
        problems.append("no process")
    if state.get('run_mode') not in ('Scan', 'Simulation'):
        problems.append("run_mode must be 'Scan' or 'Simulation'")
    return state, problems


def new_state():
    return {
        'mg_root': None, 'model_name': None, 'restriction': None,
        'defs': [], 'process': None, 'added': [],
        'run_mode': None, 'model_params': {}, 'run_params': {}, 'delphes_card': None,
        'settings': {'nevents': 1000, 'n_jobs': 10, 'iseed': 1, 'nb_core': None,
                     'madspin': False, 'madspin_card': None},
        'output_base': None, 'run_name': None, 'overwrite': False,
    }


def print_preview(state, build):
    out_dir = Path(state['output_base']) / state['run_name']
    tracker = build['tracker']
    print(f"\n{BOLD}[{'=' * 5} REVIEW BEFORE RUNNING {'=' * 5}]{RESET}")
    print(f"  Model      : {CYAN}{model_import_name(state)}{RESET}")
    for d in state.get('defs') or []:
        print(f"  Define     : {d}")
    print(f"  Process    : {CYAN}{normalize_process_line(state['process'])}{RESET}")
    for ap in state.get('added') or []:
        print(f"  Add        : add process {ap}")
    print(f"  Mode       : {state['run_mode']}")
    s = state['settings']
    print(f"  Events     : {s['nevents']}" + (" per job" if state['run_mode'] == 'Simulation' else " per point"))
    if state['run_mode'] == 'Simulation':
        print(f"  Jobs/Seeds : {s['n_jobs']} (seeds {s['iseed']}..{int(s['iseed']) + int(s['n_jobs']) - 1})")
        print(f"  Delphes    : {Path(state['delphes_card']).name if state.get('delphes_card') else 'MG default'}")
    print(f"  Cores      : {s.get('nb_core') or 'MG configuration'} | MadSpin: {'ON' if s.get('madspin') else 'OFF'}")
    edited_run = {k: v for k, v in state.get('run_params', {}).items()}
    if edited_run:
        print(f"  Run params : " + ", ".join(f"{k}={v}" for k, v in edited_run.items()))
    if state.get('model_params'):
        print(f"  Model pars : " + ", ".join(f"{k}={v}" for k, v in state['model_params'].items()))
    print(f"  Output     : {out_dir}" + (f"  {RED}(WILL BE OVERWRITTEN){RESET}" if state.get('overwrite') else ""))
    print(f"  {BOLD}Total runs : {len(tracker)}{RESET}")
    names = [t['run_name'] for t in tracker]
    shown = names if len(names) <= 8 else names[:4] + ['...'] + names[-3:]
    print(f"  Run names  : {', '.join(shown)}")
    for w in build['warnings']:
        warn(w)
    if len(tracker) > 200:
        warn(f"{len(tracker)} runs is a lot. Check the scan ranges (';' makes a Cartesian product).")
    cmds = build['commands']
    try:
        first = cmds.index(next(c for c in cmds if c.startswith('launch -n')))
        last = cmds.index('done', first)
        print(f"\n{DIM}  --- MadGraph commands of the first run ---")
        for c in cmds[first:last + 1]:
            print(f"  {c}")
        print(f"  ---{RESET}")
    except (StopIteration, ValueError):
        pass


# ==============================================================================
# 6. EXECUTION & POST-PROCESSING
# ==============================================================================

def execute_mg(inp, root, log_path):
    """
    Run MadGraph on the command file. Output is shown and written to log_path.
    MadGraph runs inside the folder of the input file, so side files it writes to
    its working directory (ME5_debug, *.inc) do not end up in the installation.
    Returns (success, error_lines).
    """
    exe = Path(root) / 'bin' / 'mg5_aMC'
    print(f"\n{YELLOW}Running MadGraph... (log: {log_path}){RESET}")
    error_lines = []
    process = None
    try:
        with open(log_path, 'w') as log:
            process = subprocess.Popen([str(exe), str(inp)], cwd=str(Path(inp).parent), stdin=subprocess.DEVNULL,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                       universal_newlines=True, bufsize=1, errors='replace')
            for line in process.stdout:
                sys.stdout.write(line)
                log.write(line)
                if MG_ERROR_PATTERNS.search(line):
                    error_lines.append(line.rstrip())
                if "Generating events" in line:
                    print_status("Gen Events", MAGENTA)
                elif "Running Pythia8" in line:
                    print_status("Pythia8", YELLOW)
                elif "Running Delphes" in line:
                    print_status("Delphes", YELLOW)
            process.wait()
    except KeyboardInterrupt:
        if process and process.poll() is None:
            print(f"\n{RED}[ABORT] Stopping MadGraph...{RESET}")
            process.terminate()
            try:
                process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                process.kill()
        return False, ['Interrupted by user (Ctrl+C)']
    except OSError as e:
        return False, [f"Could not start MadGraph: {e}"]

    ok = process.returncode == 0 and not error_lines
    if ok:
        print(f"\n{GREEN}[SUCCESS] MadGraph finished.{RESET}")
    else:
        print(f"\n{RED}[FAILED] MadGraph exit code {process.returncode}, {len(error_lines)} error line(s):{RESET}")
        for l in error_lines[:10]:
            print(f"  {RED}{l}{RESET}")
    return ok, error_lines


def merge_root(output_dir):
    print(f"\n{CYAN}[MERGE] Looking for Delphes ROOT files...{RESET}")
    if not shutil.which("hadd"):
        error("'hadd' not found (source ROOT's thisroot.sh). Skipping merge.")
        return None
    roots = sorted(Path(output_dir).glob("Events/*/*_delphes_events.root"))
    if not roots:
        warn("No *_delphes_events.root files found.")
        return None
    out = Path(output_dir) / "Delphes_Combined.root"
    res = subprocess.run(["hadd", "-f", str(out)] + [str(f) for f in roots],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
    if res.returncode != 0:
        error(f"hadd failed:\n{res.stdout[-2000:]}")
        return None
    print(f"{GREEN}Merged {len(roots)} files: {out}{RESET}")
    return out


def _normalize_run_name(name):
    m = re.fullmatch(r'run_0*(\d+)', name)
    return f"run_{int(m.group(1))}" if m else name


def read_results_summary(out_dir):
    results = {}
    f = Path(out_dir) / "results_summary.txt"
    if not f.exists():
        return results
    try:
        for line in f.read_text().splitlines():
            if not line.strip() or line.startswith('#'):
                continue
            parts = line.split()
            if len(parts) >= 4:       # run_name tag cross error [nb_event ...]
                xs, err = parts[2], parts[3]
            elif len(parts) == 3:     # run_name cross error
                xs, err = parts[1], parts[2]
            else:
                continue
            results[parts[0]] = (xs, err)
            results.setdefault(_normalize_run_name(parts[0]), (xs, err))
    except OSError as e:
        warn(f"Could not read results_summary: {e}")
    return results


def _xsec_from_banner(out_dir, run_name):
    for ban in sorted((Path(out_dir) / "Events" / run_name).glob("*_banner.txt")):
        try:
            for l in ban.read_text(errors='ignore').splitlines():
                if "Integrated weight" in l:
                    raw = l.split(':', 1)[1].strip()
                    if "+/-" in raw:
                        v, e = raw.split("+/-")
                        return v.strip(), e.strip()
                    return raw.strip(), "nan"
        except OSError:
            pass
    return None


def generate_summary(out_dir, tracker):
    """Write custom_results_summary.txt. Missing cross sections are written as nan."""
    if not tracker:
        return 0
    print(f"\n{CYAN}[SUMMARY] Generating custom results...{RESET}")
    keys = list(tracker[0]['params'].keys())

    def _num(v):
        try:
            return float(v)
        except (TypeError, ValueError):
            return None

    exp_map = {}
    for k in keys:
        vals = [abs(_num(t['params'].get(k))) for t in tracker if _num(t['params'].get(k)) is not None]
        mx = max(vals) if vals else 0.0
        exp_map[k] = math.floor(math.log10(mx)) if mx > 0 else 0

    results_map = read_results_summary(out_dir)
    header = f"{'#run_name':<30}" + "".join(f"{k:<20}" for k in keys) + f"{'cross-section':<25}{'error':<25}"
    n_missing = 0
    with open(Path(out_dir) / "custom_results_summary.txt", 'w') as f:
        f.write(header + "\n")
        for t in tracker:
            run_n = t['run_name']
            res = results_map.get(run_n) or results_map.get(_normalize_run_name(run_n)) or _xsec_from_banner(out_dir, run_n)
            if res is None:
                n_missing += 1
                val_str, err_str = "nan", "nan"
            else:
                val_str, err_str = res
            row = f"{run_n:<30}"
            for k in keys:
                p_val = _num(t['params'].get(k))
                if p_val is None:
                    cell = str(t['params'].get(k)).replace(' ', '_')
                else:
                    tgt = exp_map[k]
                    cell = f"{(p_val / (10 ** tgt)) if p_val else 0.0:.6f}e{tgt:+03d}"
                row += f"{cell:<20}"
            row += f"{val_str:<25}{err_str:<25}"
            f.write(row + "\n")
    print(f"{GREEN}Saved: {Path(out_dir) / 'custom_results_summary.txt'}{RESET}")
    if n_missing:
        warn(f"{n_missing}/{len(tracker)} run(s) have no cross section (written as nan).")
    return n_missing


def read_run_mode(run_dir):
    p = Path(run_dir) / PRESET_FILE_NAME
    if p.exists():
        try:
            return json.loads(p.read_text()).get('run_mode')
        except (OSError, ValueError):
            pass
    return None


def _parse_name_numbers(run_name):
    """Recover scan values from a run folder name (old-style fallback)."""
    vals = []
    for tok in run_name.split('_'):
        if tok == 'run' or not tok:
            continue
        m = re.fullmatch(r'(-?[\d.]+(?:e[+-]?\d+)?)x(-?[\d.]+(?:e[+-]?\d+)?)', tok)
        if m:
            vals.append(float(m.group(1)) + float(m.group(2)))
            continue
        try:
            vals.append(float(tok))
            continue
        except ValueError:
            pass
        if re.fullmatch(r'm?\d+(p\d+)?', tok):
            vals.append(float(tok.replace('p', '.').replace('m', '-')))
    return vals


def load_scan_data(run_dir, verbose=True):
    """
    Returns (matrix, headers, n_params) or (None, None, None).
    matrix columns: params..., cross section, error.  Failed runs are dropped.
    """
    import numpy as np
    run_dir = Path(run_dir)
    custom_summary = run_dir / "custom_results_summary.txt"

    if custom_summary.exists():
        try:
            lines = custom_summary.read_text().splitlines()
            if not lines:
                return None, None, None
            headers = lines[0].replace('#', '').split()
            if len(headers) < 4:
                return None, None, None
            param_names = headers[1:-2]
            data, dropped = [], 0
            for line in lines[1:]:
                parts = line.split()
                if len(parts) != len(headers):
                    continue
                try:
                    row = [float(x) for x in parts[1:]]
                except ValueError:
                    continue
                xs, er = row[-2], row[-1]
                if math.isnan(xs) or (xs == 0.0 and er == 0.0):
                    dropped += 1
                    continue
                if math.isnan(er):
                    row[-1] = 0.0
                data.append(row)
            if dropped and verbose:
                warn(f"{dropped} failed run(s) without cross section were skipped.")
            if not data:
                return None, None, None
            matrix = np.array(data)
            if 'ebeam1' in param_names and 'ebeam2' in param_names:
                i1, i2 = param_names.index('ebeam1'), param_names.index('ebeam2')
                sqrt_s = matrix[:, i1] + matrix[:, i2]
                keep = [i for i in range(matrix.shape[1]) if i not in (i1, i2)]
                matrix = np.insert(matrix[:, keep], 0, sqrt_s, axis=1)
                param_names = ['sqrt_s'] + [p for p in param_names if p not in ('ebeam1', 'ebeam2')]
            return matrix, param_names + ["Cross Section [pb]", "Error [pb]"], matrix.shape[1] - 2
        except Exception as e:
            if verbose:
                error(f"Reading {custom_summary.name} failed: {e}")

    summary_file = run_dir / "results_summary.txt"
    if not summary_file.exists():
        return None, None, None
    rows = []
    for name, (xs, err) in read_results_summary(run_dir).items():
        if _normalize_run_name(name) != name and name.startswith('run_'):
            continue
        try:
            xs_f, err_f = float(xs), float(err)
        except ValueError:
            continue
        vals = _parse_name_numbers(name)
        if vals:
            rows.append((tuple(vals), xs_f, err_f))
    if not rows:
        return None, None, None
    n = min(len(r[0]) for r in rows)
    matrix = np.array([list(r[0][:n]) + [r[1], r[2]] for r in rows])
    headers = [f"Param_{i + 1}" for i in range(n)] + ["Cross Section [pb]", "Error [pb]"]
    return matrix, headers, n


# ==============================================================================
# 7. FITTING & PLOTTING
# ==============================================================================

def perform_analysis_fit(x, y, y_err, fit_type, allow_resonance=True):
    """
    Fit y(x). fit_type: Linear/Quadratic/Cubic/Auto.
    Auto picks the model with the lowest AIC (chi^2 + 2k when errors are known).
    Returns (x_smooth, y_smooth, label) or (None, None, reason).
    """
    import numpy as np
    from scipy.optimize import curve_fit

    x = np.asarray(x, float)
    y = np.asarray(y, float)
    y_err = np.asarray(y_err, float) if y_err is not None else None
    if len(x) < 3:
        return None, None, "Insufficient Data"

    use_sigma = y_err is not None and np.all(np.isfinite(y_err)) and np.all(y_err > 0)
    sigma = y_err if use_sigma else None
    x_scale = np.max(np.abs(x)) or 1.0

    def breit_wigner(s_root, M, Gamma, A):
        s = s_root ** 2
        return A / ((s - M ** 2) ** 2 + (M * Gamma) ** 2)

    def interference(s_root, M, Gamma, A, B, cont_a, cont_b):
        s = s_root ** 2
        den = (s - M ** 2) ** 2 + (M * Gamma) ** 2
        return A / den + B * (s - M ** 2) / den + cont_a / s + cont_b

    def continuum(s_root, a, b):
        return a / s_root ** 2 + b

    def cubic(val, a, b, c, d):
        v = val / x_scale
        return a * v ** 3 + b * v ** 2 + c * v + d

    def quadratic(val, a, b, c):
        v = val / x_scale
        return a * v ** 2 + b * v + c

    def linear(val, a, b):
        v = val / x_scale
        return a * v + b

    x_smooth = np.linspace(x.min(), x.max(), 300)

    def _fit(func, p0=None, maxfev=10000):
        popt, _ = curve_fit(func, x, y, p0=p0, sigma=sigma, absolute_sigma=use_sigma, maxfev=maxfev)
        resid = y - func(x, *popt)
        k = len(popt)
        if use_sigma:
            chi2 = float(np.sum((resid / y_err) ** 2))
            score = chi2 + 2 * k
        else:
            sse = float(np.sum(resid ** 2))
            chi2 = sse
            score = len(x) * math.log(sse / len(x)) + 2 * k if sse > 0 else -np.inf
        ndf = len(x) - k
        return popt, chi2, ndf, score

    def _label(name, chi2, ndf):
        if use_sigma and ndf > 0:
            return f"{name} (chi2/ndf={chi2 / ndf:.2f})"
        return name

    simple = {'Linear': linear, 'Quadratic': quadratic, 'Cubic': cubic}
    if fit_type in simple:
        func = simple[fit_type]
        try:
            popt, chi2, ndf, _ = _fit(func)
            return x_smooth, func(x_smooth, *popt), _label(fit_type, chi2, ndf)
        except Exception:
            return None, None, "Fit Error"

    candidates = []
    if allow_resonance and np.all(x > 0):
        idx_max = int(np.argmax(y))
        M_guess = x[idx_max]
        above = np.where(y >= y[idx_max] / 2.0)[0]
        G_guess = (x[above[-1]] - x[above[0]]) if len(above) > 1 else M_guess * 0.01
        G_guess = G_guess or M_guess * 0.01
        candidates.append(("Breit-Wigner", breit_wigner, [M_guess, G_guess, y[idx_max] * (M_guess * G_guess) ** 2], 10000, 1))
        s_last = x[-1] ** 2
        ca = y[-1] * s_last
        peak = y[idx_max] - ca / M_guess ** 2
        if peak < 0:
            peak = y[idx_max] * 0.1
        candidates.append(("Interference", interference,
                           [M_guess, G_guess, peak * (M_guess * G_guess) ** 2, 0.0, ca, 0.0], 100000, 1))
        candidates.append(("Continuum (1/s)", continuum, None, 10000, None))
    candidates += [("Cubic", cubic, None, 10000, None), ("Quadratic", quadratic, None, 10000, None),
                   ("Linear", linear, None, 10000, None)]

    best = None
    for name, func, p0, maxfev, width_idx in candidates:
        n_par = len(p0) if p0 is not None else func.__code__.co_argcount - 1
        if len(x) <= n_par:
            continue
        try:
            popt, chi2, ndf, score = _fit(func, p0, maxfev)
        except Exception:
            continue
        if width_idx is not None and popt[width_idx] <= 0:
            continue
        if not np.all(np.isfinite(popt)):
            continue
        if best is None or score < best[0]:
            label = name
            if name == "Breit-Wigner":
                label = f"Breit-Wigner (M={popt[0]:.4g}, Γ={popt[1]:.3g})"
            best = (score, func, popt, _label(label, chi2, ndf))
    if best is None:
        return None, None, "Fit Error"
    return x_smooth, best[1](x_smooth, *best[2]), best[3]


def axis_label(name):
    if name == 'sqrt_s':
        return r'$\sqrt{s}$ [GeV]'
    if any(name.lower().startswith(p) for p in ('m', 'w', 'pt', 'ebeam', 'scale', 'ht')):
        return f"{name} [GeV]"
    return name


def _interactive_backend():
    import matplotlib
    return matplotlib.get_backend().lower() not in ('agg', 'pdf', 'svg', 'ps', 'cairo', 'template')


def draw_1d(active_scans, settings):
    import numpy as np
    import matplotlib.pyplot as plt
    colors = ['black', 'blue', 'red', 'green', 'purple', 'orange', 'cyan']
    fig = plt.figure(figsize=(10, 6))
    fit_texts = []
    for idx, scan in enumerate(active_scans):
        x, y, y_err = scan['data'][:, 0], scan['data'][:, 1], scan['data'][:, 2]
        order = np.argsort(x)
        x, y, y_err = x[order], y[order], y_err[order]
        mask = np.ones_like(x, dtype=bool)
        if settings['zoom_active']:
            mask = ((x >= settings['xmin']) & (x <= settings['xmax']) &
                    (y >= settings['ymin']) & (y <= settings['ymax']))
        xp, yp, ep = x[mask], y[mask], y_err[mask]
        if len(xp) == 0:
            continue
        c_data = colors[idx % len(colors)]
        c_fit = colors[(idx + 2) % len(colors)]
        plt.errorbar(xp, yp, yerr=ep, fmt='o', color=c_data, label=f"{scan['name']} (Data)",
                     alpha=0.7, markersize=3, capsize=2)
        fit_type = settings['fit_type'] if settings['zoom_active'] else scan['fit_type']
        if fit_type != 'None':
            fx, fy, feq = perform_analysis_fit(xp, yp, ep, fit_type,
                                               allow_resonance=(scan['headers'][0] == 'sqrt_s'))
            if fx is not None:
                plt.plot(fx, fy, '-', color=c_fit, linewidth=2, label=f"{scan['name']} {feq}")
            fit_texts.append(f"{scan['name']}: {feq}")
    plt.xlabel(axis_label(active_scans[0]['headers'][0]))
    plt.ylabel("Cross Section [pb]")
    plt.yscale(settings['y_scale'])
    plt.title("Comparison Plot" + (" [ZOOM]" if settings['zoom_active'] else ""))
    plt.grid(True, linestyle=':', alpha=0.6)
    plt.legend()
    plt.tight_layout()
    return fig, fit_texts


def _grid_2d(x_raw, y_raw, z_raw):
    import numpy as np
    from scipy.interpolate import griddata, NearestNDInterpolator
    x_min, x_max, y_min, y_max = x_raw.min(), x_raw.max(), y_raw.min(), y_raw.max()
    xr = (x_max - x_min) or 1.0
    yr = (y_max - y_min) or 1.0
    xn, yn = (x_raw - x_min) / xr, (y_raw - y_min) / yr
    res = 200
    Xn, Yn = np.meshgrid(np.linspace(0, 1, res), np.linspace(0, 1, res))
    Zi = None
    for method in ('cubic', 'linear'):
        try:
            Zi = griddata((xn, yn), z_raw, (Xn, Yn), method=method)
            break
        except Exception as e:
            warn(f"{method} interpolation failed ({e}).")
    nearest = NearestNDInterpolator(list(zip(xn, yn)), z_raw)
    if Zi is None:
        Zi = nearest(Xn, Yn)
    elif np.isnan(Zi).any():
        Zi = np.where(np.isnan(Zi), nearest(Xn, Yn), Zi)
    Zi = np.clip(Zi, z_raw.min(), z_raw.max())   # cubic overshoot (e.g. negative xsec)
    return Xn * xr + x_min, Yn * yr + y_min, Zi


def draw_2d(scan, ix, iy, slice_mask, mode, log_color):
    import numpy as np
    import matplotlib.pyplot as plt
    from matplotlib.colors import LogNorm
    d = scan['data'][slice_mask]
    x_raw, y_raw, z_raw = d[:, ix], d[:, iy], d[:, -2]
    if len(np.unique(x_raw)) < 2 or len(np.unique(y_raw)) < 2:
        raise ValueError("Need at least 2 distinct values on each axis for a 2D plot.")
    Xi, Yi, Zi = _grid_2d(x_raw, y_raw, z_raw)
    norm = None
    if log_color:
        if np.all(z_raw > 0):
            norm = LogNorm(vmin=z_raw.min(), vmax=z_raw.max())
        else:
            warn("Log colour scale needs positive values; using linear.")
    fig = plt.figure(figsize=(10, 8))
    if mode == 'contour':
        try:
            levels = np.geomspace(z_raw.min(), z_raw.max(), 50) if norm else 50
            cntr = plt.contourf(Xi, Yi, Zi, levels=levels, cmap="viridis", norm=norm)
            cbar = plt.colorbar(cntr)
            plt.contour(Xi, Yi, Zi, levels=10, colors='k', linewidths=0.5, alpha=0.3)
        except Exception:
            mesh = plt.pcolormesh(Xi, Yi, Zi, shading='auto', cmap="viridis", norm=norm)
            cbar = plt.colorbar(mesh)
        plt.title(f"2D Contour: {scan['name']}")
    else:
        mesh = plt.pcolormesh(Xi, Yi, Zi, shading='auto', cmap="inferno", norm=norm)
        cbar = plt.colorbar(mesh)
        plt.title(f"2D Heatmap: {scan['name']}")
    cbar.set_label("Cross Section [pb]")
    plt.xlabel(axis_label(scan['headers'][ix]))
    plt.ylabel(axis_label(scan['headers'][iy]))
    plt.plot(x_raw, y_raw, 'k.', markersize=2, alpha=0.3)
    plt.tight_layout()
    return fig


def save_figure(fig, run_dir, stem, extra_text=None):
    paths = []
    for ext in ('png', 'pdf'):
        p = Path(run_dir) / f"{stem}.{ext}"
        fig.savefig(p, dpi=200)
        paths.append(p)
    if extra_text:
        (Path(run_dir) / f"{stem}_fit.txt").write_text("\n".join(extra_text) + "\n")
    print(f"{GREEN}Saved: {', '.join(str(p) for p in paths)}{RESET}")
    return paths


def save_default_plot(run_dir):
    """Non-interactive: 1D plot with auto fit, or 2D heatmap of the first two parameters."""
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    import numpy as np
    data, headers, n_p = load_scan_data(run_dir)
    if data is None:
        warn("No scan data to plot.")
        return None
    scan = {'name': Path(run_dir).name, 'data': data, 'headers': headers, 'n_params': n_p, 'fit_type': 'Auto'}
    if n_p == 1:
        settings = {'zoom_active': False, 'fit_type': 'Auto', 'y_scale': 'linear'}
        fig, txt = draw_1d([scan], settings)
        paths = save_figure(fig, run_dir, "scan_plot", txt)
    else:
        fig = draw_2d(scan, 0, 1, np.ones(len(data), bool), 'heatmap', False)
        paths = save_figure(fig, run_dir, "scan_heatmap")
    plt.close(fig)
    return paths


def plot_manager(initial_dir):
    try:
        import matplotlib.pyplot as plt
        import numpy as np
        import scipy  # noqa: F401
    except ImportError:
        error("Missing libraries (matplotlib, numpy, scipy).")
        return
    initial_dir = Path(initial_dir)
    if read_run_mode(initial_dir) == 'Simulation':
        warn("This is a Simulation run (seeds, not a parameter scan). Use the Delphes ROOT output instead.")
        return
    data, headers, n_p = load_scan_data(initial_dir)
    if data is None:
        error(f"Could not load scan data from {initial_dir.name}")
        return
    if n_p < 1:
        error("This run has no scanned parameter.")
        return

    print(f"\n{CYAN}[DATA] Loaded {len(data)} points from {initial_dir.name}{RESET}")
    print(f"  Columns: {headers}")
    for i in range(n_p):
        print(f"  {headers[i]}: {data[:, i].min():.4g} .. {data[:, i].max():.4g}")
    print(f"  Cross Section: {data[:, -2].min():.4g} .. {data[:, -2].max():.4g} pb")
    show_ok = _interactive_backend()
    if not show_ok:
        warn("No interactive display available: use the 'Save' options to write PNG/PDF files.")

    try:
        if n_p == 1:
            _plot_manager_1d(initial_dir, data, headers, show_ok)
        else:
            _plot_manager_2d(initial_dir, data, headers, n_p, show_ok)
    except GoBack:
        pass


FIT_MENU = {'1': 'Linear', '2': 'Quadratic', '3': 'Cubic', '4': 'Auto', '5': 'None'}


def _ask_fit(default='4'):
    print(f"  1) {MAGENTA}Linear{RESET}  2) {MAGENTA}Quadratic{RESET}  3) {MAGENTA}Cubic{RESET}  "
          f"4) {GREEN}Auto-Fit{RESET} (lowest AIC; resonance shapes only vs sqrt_s)  5) No fit")
    return FIT_MENU[smart_input("Select Fit", valid_range=list(FIT_MENU), default=default)]


def _plot_manager_1d(initial_dir, data, headers, show_ok):
    import matplotlib.pyplot as plt
    print(f"\n{BOLD}[{'=' * 5} FIT MODEL SELECTION: {initial_dir.name} {'=' * 5}]{RESET}")
    active = [{'name': initial_dir.name, 'data': data, 'headers': headers, 'n_params': 1, 'fit_type': _ask_fit()}]
    settings = {'zoom_active': False, 'xmin': None, 'xmax': None, 'ymin': None, 'ymax': None,
                'fit_type': 'Auto', 'y_scale': 'linear'}
    while True:
        if show_ok:
            fig, _ = draw_1d(active, settings)
            print(f"\n{CYAN}[INFO] Plot opened (close the window to continue).{RESET}")
            plt.show()
            plt.close(fig)
        print(f"\n{BOLD}[{'=' * 5} ANALYSIS MENU {'=' * 5}]{RESET}")
        print(f"  1) {GREEN}Add Another Scan{RESET}")
        print(f"  2) {YELLOW}Zoom & Refit{RESET}")
        print(f"  3) {MAGENTA}Clear Zoom{RESET}")
        print(f"  4) {RED}Clear Added Scans{RESET}")
        print(f"  5) {CYAN}Toggle Y-Axis (Current: {settings['y_scale']}){RESET}")
        print(f"  6) {MAGENTA}Change Fit Model{RESET}")
        print(f"  7) {GREEN}Save Plot (PNG + PDF + fit info){RESET}")
        print(f"  0) {BOLD}Exit Analysis{RESET}")
        try:
            choice = smart_input("Action", valid_range=[str(i) for i in range(8)], default='0')
        except GoBack:
            break
        if choice == '0':
            break
        try:
            if choice == '1':
                parent = initial_dir.parent
                runs = sorted([d for d in parent.iterdir() if d.is_dir() and d.name != initial_dir.name
                               and not d.name.startswith(STAGING_PREFIX)], key=lambda p: p.name)
                if not runs:
                    warn("No other runs in this folder.")
                    continue
                print(f"\n{BOLD}[AVAILABLE RUNS in {parent}]{RESET}")
                for i, r in enumerate(runs, 1):
                    print(f" {i}) {r.name}")
                sel = smart_input("Select Run", valid_range=range(1, len(runs) + 1))
                target = runs[int(sel) - 1]
                d, h, n = load_scan_data(target)
                if d is None:
                    error("No scan data in that run.")
                elif n != 1:
                    error(f"That run has {n} scanned parameters; only 1D scans can be compared here.")
                else:
                    if h[0] != headers[0]:
                        warn(f"x-axis differs ({h[0]} vs {headers[0]}).")
                    active.append({'name': target.name, 'data': d, 'headers': h, 'n_params': n, 'fit_type': 'Auto'})
            elif choice == '2':
                vals = []
                for lbl, inf in (("Min X", -math.inf), ("Max X", math.inf), ("Min Y", -math.inf), ("Max Y", math.inf)):
                    raw = smart_input(lbl, default="")
                    vals.append(float(raw) if raw != "" else inf)
                settings['xmin'], settings['xmax'], settings['ymin'], settings['ymax'] = vals
                settings['fit_type'] = _ask_fit()
                settings['zoom_active'] = True
            elif choice == '3':
                settings['zoom_active'] = False
            elif choice == '4':
                active = [active[0]]
                settings['zoom_active'] = False
            elif choice == '5':
                settings['y_scale'] = 'log' if settings['y_scale'] == 'linear' else 'linear'
            elif choice == '6':
                ft = _ask_fit()
                for s in active:
                    s['fit_type'] = ft
                settings['fit_type'] = ft
            elif choice == '7':
                fig, txt = draw_1d(active, settings)
                stem = smart_input("File name (without extension)", default="scan_plot")
                save_figure(fig, initial_dir, sanitize_name(stem), txt)
                plt.close(fig)
        except GoBack:
            continue
        except ValueError as e:
            error(f"Invalid number: {e}")


def _plot_manager_2d(initial_dir, data, headers, n_p, show_ok):
    import numpy as np
    import matplotlib.pyplot as plt
    scan = {'name': initial_dir.name, 'data': data, 'headers': headers}
    ix, iy = 0, 1
    slice_mask = np.ones(len(data), bool)
    log_color = False
    mode = 'contour'

    def choose_axes():
        nonlocal ix, iy, slice_mask
        print(f"\n{BOLD}--- PARAMETERS ---{RESET}")
        for i in range(n_p):
            print(f" {i + 1}) {headers[i]}")
        ix = int(smart_input("X axis", valid_range=range(1, n_p + 1), default=str(ix + 1))) - 1
        y_opts = [str(i) for i in range(1, n_p + 1) if i != ix + 1]
        y_def = str(iy + 1) if str(iy + 1) in y_opts else y_opts[0]
        iy = int(smart_input("Y axis", valid_range=y_opts, default=y_def)) - 1
        slice_mask = np.ones(len(data), bool)
        for k in range(n_p):
            if k in (ix, iy):
                continue
            uniq = np.unique(data[:, k])
            if len(uniq) == 1:
                continue
            print(f"\n{headers[k]} varies too. Fix it to one value (slice):")
            for i, u in enumerate(uniq, 1):
                print(f" {i}) {u:g}")
            sel = int(smart_input("Value", valid_range=range(1, len(uniq) + 1), default='1')) - 1
            slice_mask &= np.isclose(data[:, k], uniq[sel])

    if n_p > 2:
        info(f"{n_p} scanned parameters: choose the two axes and fix the others.")
        try:
            choose_axes()
        except GoBack:
            return

    while True:
        print(f"\n{BOLD}[{'=' * 5} 2D VISUALIZATION: {headers[ix]} vs {headers[iy]} {'=' * 5}]{RESET}")
        print(f"  1) {MAGENTA}Contour Plot{RESET}")
        print(f"  2) {MAGENTA}Heatmap{RESET}")
        print(f"  3) {CYAN}Toggle colour scale (Current: {'log' if log_color else 'linear'}){RESET}")
        print(f"  4) {YELLOW}Choose axes / slice{RESET}")
        print(f"  5) {GREEN}Save current mode ({mode}) as PNG + PDF{RESET}")
        print(f"  0) {RED}Back to Menu{RESET}")
        try:
            v = smart_input("Select Mode", valid_range=['0', '1', '2', '3', '4', '5'], default='1')
            if v == '0':
                break
            if v == '3':
                log_color = not log_color
                continue
            if v == '4':
                if n_p == 2:
                    ix, iy = iy, ix
                    info("Axes swapped.")
                else:
                    choose_axes()
                continue
            if v in ('1', '2'):
                mode = 'contour' if v == '1' else 'heatmap'
            print(f"{YELLOW}[INFO] Interpolating data grid...{RESET}")
            fig = draw_2d(scan, ix, iy, slice_mask, mode, log_color)
            if v == '5':
                stem = smart_input("File name (without extension)", default=f"scan_{mode}")
                save_figure(fig, initial_dir, sanitize_name(stem))
            elif show_ok:
                plt.show()
            else:
                warn("No display: use option 5 to save.")
            plt.close(fig)
        except GoBack:
            continue
        except ValueError as e:
            error(str(e))


# ==============================================================================
# 8. RUN ORCHESTRATION
# ==============================================================================

def write_input_files(state, build, target_dir):
    target_dir = Path(target_dir)
    target_dir.mkdir(parents=True, exist_ok=True)
    inp = target_dir / "mg_input.sh"
    inp.write_text("\n".join(build['commands']) + "\n")
    if state['run_mode'] == 'Scan' and build['tracker']:
        keys = []
        for t in build['tracker']:
            for k in t['params']:
                if k not in keys:
                    keys.append(k)
        with open(target_dir / "run_config.csv", 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=['run_name'] + keys)
            w.writeheader()
            for t in build['tracker']:
                w.writerow({'run_name': t['run_name'], **t['params']})
    (target_dir / PRESET_FILE_NAME).write_text(json.dumps(preset_from_state(state), indent=2) + "\n")
    return inp


def run_workflow(state, build, interactive=True):
    """Execute MadGraph for a built state. Returns True on success."""
    output_base = Path(state['output_base'])
    out_dir = output_base / state['run_name']
    if out_dir.exists():
        if state.get('overwrite'):
            info(f"Removing old {out_dir}")
            shutil.rmtree(out_dir)
        else:
            error(f"{out_dir} exists and overwrite was not confirmed.")
            return False
    staging = output_base / f"{STAGING_PREFIX}{state['run_name']}"
    if staging.exists():
        shutil.rmtree(staging)
    inp = write_input_files(state, build, staging)
    log_path = staging / "mg_run.log"

    if state['run_mode'] == 'Simulation':
        for p in check_simulation_tools(state['mg_root']):
            warn(p)

    t0 = time.time()
    ok, _ = execute_mg(inp, state['mg_root'], log_path)
    dt = time.time() - t0

    if out_dir.exists():
        for f in staging.iterdir():
            dest = out_dir / f.name
            if dest.exists():
                dest.unlink()
            shutil.move(str(f), str(dest))
        staging.rmdir()
        final = out_dir
    else:
        error(f"MadGraph did not create {out_dir}. Input/log kept in {staging}")
        return False

    print(f"{CYAN}[INFO] Elapsed: {dt / 60:.1f} min. Files: {final}{RESET}")
    n_missing = generate_summary(out_dir, build['tracker'])
    if n_missing:
        ok = False
    if not ok:
        print(f"{RED}[RESULT] Run finished WITH PROBLEMS - check {out_dir / 'mg_run.log'}{RESET}")
    if state['run_mode'] == 'Simulation':
        merge_root(out_dir)
    elif n_missing < len(build['tracker']):
        if interactive:
            plot_manager(out_dir)
        else:
            try:
                save_default_plot(out_dir)
            except Exception as e:
                warn(f"Plot failed: {e}")
    return ok


def run_batch(preset_path):
    state, problems = state_from_preset(preset_path)
    for k in ('output_base', 'run_name'):
        if not state.get(k):
            problems.append(f"'{k}' is required in batch mode")
    if problems:
        for p in problems:
            error(p)
        return 2
    Path(state['output_base']).mkdir(parents=True, exist_ok=True)
    state['run_name'] = sanitize_name(state['run_name'])
    out_dir = Path(state['output_base']) / state['run_name']
    if out_dir.exists():
        new = unique_dir(out_dir)
        warn(f"{out_dir.name} exists; using {new.name} (batch mode never deletes).")
        state['run_name'] = new.name
    state['overwrite'] = False
    build = build_mg_commands(state, Path(state['output_base']) / state['run_name'])
    if build['errors']:
        for e in build['errors']:
            error(e)
        return 2
    print_preview(state, build)
    return 0 if run_workflow(state, build, interactive=False) else 1


def select_run_directory():
    out_dir = get_output_directory_from_user()
    runs = sorted([d for d in out_dir.iterdir() if d.is_dir() and not d.name.startswith(STAGING_PREFIX)],
                  key=lambda x: x.stat().st_mtime, reverse=True)
    if not runs:
        warn(f"No run folders in {out_dir}.")
        raise GoBack()
    print(f"\n[{'=' * 5} AVAILABLE RUNS {'=' * 5}]")
    for i, r in enumerate(runs, 1):
        mode = read_run_mode(r)
        status = f"{RED}[NO DATA]{RESET}"
        custom = r / "custom_results_summary.txt"
        if custom.exists() or (r / "results_summary.txt").exists():
            status = f"{GREEN}[READY]{RESET}"
            if custom.exists():
                try:
                    with open(custom) as f:
                        n_cols = len(f.readline().replace('#', '').split())
                    n_p = n_cols - 3
                    if {'ebeam1', 'ebeam2'} <= set(custom.read_text().splitlines()[0].split()):
                        n_p -= 1
                    if n_p > 1 and mode != 'Simulation':
                        status += f" {GREEN}[{n_p}D]{RESET}"
                except (OSError, IndexError):
                    pass
        if mode == 'Simulation':
            status += f" {DIM}[SIM]{RESET}"
        print(f" {i:>2}) {r.name} {status}")
    idx = int(smart_input("Select Run", valid_range=range(1, len(runs) + 1), default='1')) - 1
    return runs[idx]


def main_menu():
    print(f"\n{BOLD}[{'=' * 5} MG5 WORKFLOW v{__version__} {'=' * 5}]{RESET}")
    print(f"  1) {GREEN}Start New Simulation{RESET}")
    print(f"  2) {MAGENTA}Plot/Analyze Existing Scan{RESET}")
    print(f"  3) {CYAN}Load Preset (JSON){RESET}")
    print(f"  0) {RED}Exit{RESET}")
    return smart_input("Select Option", valid_range=['0', '1', '2', '3'], default='1')


def interactive_main(state=None):
    """
    Steps: 0 menu | 1 model | 2 process | 3 mode | 4 parameters | 5 settings |
           6 output/run name | 7 review & action | 99 plot
    """
    state = state or new_state()
    step = 4 if state.get('process') else 0
    build = None

    while True:
        try:
            if step == 0:
                choice = main_menu()
                if choice == '0':
                    sys.exit(0)
                elif choice == '1':
                    step = 1
                elif choice == '2':
                    step = 99
                else:
                    path = Path(smart_input("Preset file path")).expanduser()
                    if not path.is_file():
                        error("File not found.")
                        continue
                    loaded, problems = state_from_preset(path)
                    if problems:
                        for p in problems:
                            error(p)
                        continue
                    state = loaded
                    info(f"Preset loaded: {state['model_name']} | {state['process']} | {state['run_mode']}")
                    step = 4
            elif step == 1:
                get_model_from_user(state)
                step = 2
            elif step == 2:
                state['process'], state['defs'], state['added'] = get_process_definition_from_user(state)
                step = 3
            elif step == 3:
                print(f"\n{BOLD}[RUN MODE]{RESET}")
                print(f"  {GREEN}1) Scan{RESET}        (cross sections vs parameters, no shower)")
                print(f"  {YELLOW}2) Simulation{RESET}  (Pythia8 + Delphes, several seeds)")
                default = '2' if state.get('run_mode') == 'Simulation' else '1'
                sel = smart_input("Select", valid_range=['1', '2'], default=default)
                state['run_mode'] = 'Scan' if sel == '1' else 'Simulation'
                step = 4
            elif step == 4:
                act = modify_parameters(state)
                step = 3 if act == 'BACK' else 5
            elif step == 5:
                get_settings_from_user(state)
                step = 6
            elif step == 6:
                get_run_name_from_user(state)
                step = 7
            elif step == 7:
                out_dir = Path(state['output_base']) / state['run_name']
                build = build_mg_commands(state, out_dir)
                if build['errors']:
                    for e in build['errors']:
                        error(e)
                    info("Returning to the configuration menu.")
                    step = 4
                    continue
                print_preview(state, build)
                print(f"\n  1) {GREEN}Run now{RESET}")
                print(f"  2) {BLUE}Generate input only{RESET}")
                print(f"  3) {CYAN}Save preset (JSON){RESET}")
                print(f"  0) {YELLOW}Back (edit parameters){RESET}")
                act = smart_input("Action", valid_range=['0', '1', '2', '3'], default='1')
                if act == '0':
                    step = 4
                elif act == '3':
                    default_p = Path(state['output_base']) / f"{state['run_name']}_preset.json"
                    p = Path(smart_input("Preset path", default=str(default_p))).expanduser()
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text(json.dumps(preset_from_state(state), indent=2) + "\n")
                    print(f"{GREEN}Saved: {p}{RESET}")
                elif act == '2':
                    target = unique_dir(Path(state['output_base']) / f"{state['run_name']}_input")
                    inp = write_input_files(state, build, target)
                    print(f"{GREEN}Input generated: {inp}{RESET}")
                    print(f"Run it with: {CYAN}{Path(state['mg_root']) / 'bin' / 'mg5_aMC'} {inp}{RESET}")
                    step = 0
                else:
                    run_workflow(state, build, interactive=True)
                    state['overwrite'] = False
                    step = 0
            elif step == 99:
                run_dir = select_run_directory()
                plot_manager(run_dir)
                step = 0
        except GoBack:
            if step == 99:
                step = 0
            elif step == 7:
                step = 6
            elif step > 0:
                step -= 1
            else:
                sys.exit(0)
        except KeyboardInterrupt:
            print(f"\n{RED}Interrupted. Bye.{RESET}")
            sys.exit(0)
        except SystemExit:
            raise
        except Exception as e:
            print(f"\n{RED}[UNEXPECTED ERROR] {type(e).__name__}: {e}{RESET}")
            traceback.print_exc()
            info("Returning to the main menu. Your settings are kept.")
            step = 0


def main():
    global CONFIG_FILE
    args = parse_arguments()
    if args.ini:
        CONFIG_FILE = Path(args.ini).expanduser()
    if args.reset:
        clear_saved_config()
    if args.plot:
        plot_manager(Path(args.plot).expanduser())
        return 0
    if args.preset:
        if args.batch:
            return run_batch(Path(args.preset).expanduser())
        state, problems = state_from_preset(Path(args.preset).expanduser())
        if problems:
            for p in problems:
                error(p)
            return 2
        interactive_main(state)
        return 0
    if args.batch:
        error("--batch needs --preset")
        return 2
    interactive_main()
    return 0


if __name__ == "__main__":
    sys.exit(main())
