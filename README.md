# mg5-workflow

A terminal front-end for [MadGraph5_aMC@NLO](https://launchpad.net/mg5amcnlo) (LO) that takes care of the
repetitive part of a phenomenology study: choosing the model, writing the process,
editing the run and parameter cards, launching the same process for many parameter
points, running Pythia8 + Delphes, and collecting the cross sections into a table
that can be fitted and plotted.

Everything is done from menus, but the script always shows the exact MadGraph
commands before it runs them and stores the command file, the full MadGraph log
and the configuration in the output folder.

![Z line shape scan](docs/figures/zpeak_1d.png)

## Features

- **Scan mode**: cross sections as a function of any model or run card parameter.
  Sync scans (`100:200:10`, parameters move together), grid scans (`100;200;10`,
  Cartesian product) and value lists (`10, 20, 50`) can be combined freely.
- **Simulation mode**: several jobs with consecutive seeds, Pythia8 + Delphes
  (any detector card, including your own), optional MadSpin, Delphes ROOT files
  merged with `hadd` at the end.
- **Analysis**: 1D plots with error bars and fits (polynomial, or Breit-Wigner /
  interference / continuum when the scanned variable is √s, chosen by AIC),
  comparison of several scans, 2D contour and heatmap plots, PDF/PNG export.
- **Presets**: the whole configuration is saved as JSON and can be re-run without
  any interaction (`--batch`), e.g. on a remote machine.
- Run card defaults are read from your MadGraph installation, and only the
  parameters you change are written to the cards.
- Failed runs are detected from the MadGraph output (MadGraph itself returns exit
  code 0 on most errors).

## Requirements

- MadGraph5_aMC@NLO 3.x (tested with 3.5.6)
- Python 3.8+ with numpy, scipy and matplotlib (only needed for fitting and plotting)
- For Simulation mode: Pythia8 and Delphes installed from the MadGraph shell
  (`install pythia8`, `install Delphes`)
- Optional: ROOT (`hadd`) to merge the Delphes output

## Installation

```bash
git clone https://github.com/kayaoguzhan2/mg5-workflow.git
cd mg5-workflow
pip install -r requirements.txt
```

The script can live anywhere; it does not have to be inside the MadGraph folder and
it does not modify the MadGraph installation.

## Usage

```bash
python3 mg5_workflow.py                              # interactive menus
python3 mg5_workflow.py --preset scan.json           # load a preset, then edit/run
python3 mg5_workflow.py --preset scan.json --batch   # run a preset without questions
python3 mg5_workflow.py --plot ~/MG_RUNS/zpeak       # analyse an existing run
python3 mg5_workflow.py --reset                      # forget saved paths
```

At every prompt: Enter takes the default, `b` goes back, `help` explains the field,
`reset` restores a parameter's default and `kill` exits.

A minimal preset for a 2D scan of the Z peak:

```json
{
  "mg_root": "/home/user/MG5_aMC_v3_5_6",
  "model_name": "sm",
  "process": "e+ e- > mu+ mu-",
  "run_mode": "Scan",
  "model_params": {"MZ": "90;92;0.5"},
  "run_params": {"lpp1": "0", "lpp2": "0", "ebeam1": "45:46:0.25",
                 "ebeam2": "45:46:0.25", "use_syst": "False"},
  "settings": {"nevents": 500, "nb_core": 8},
  "output_base": "/home/user/MG_RUNS",
  "run_name": "zpeak_2d"
}
```

<img src="docs/figures/zpeak_2d.png" width="480" alt="2D scan of sqrt(s) against MZ">

## Documentation

The full manual, with the scan syntax, all menus, the output files and a
troubleshooting section, is in [docs/mg5_workflow_manual.pdf](docs/mg5_workflow_manual.pdf).

## Output

Each run is a normal MadGraph process folder with a few extra files:

| File | Content |
|---|---|
| `mg_input.sh` | MadGraph command file that was executed |
| `mg_run.log` | complete MadGraph output |
| `workflow_preset.json` | configuration of the run (can be loaded again) |
| `run_config.csv` | parameter values of every scan point |
| `custom_results_summary.txt` | parameters, cross section and error of every run |
| `Delphes_Combined.root` | merged Delphes output (Simulation mode) |

## Limitations

- Leading order only. NLO processes (`[QCD]`, `[QED]`) need different launch
  switches and are not supported.
- In Simulation mode every job repeats the integration; gridpacks are not used yet.

## License

MIT, see [LICENSE](LICENSE). MadGraph5_aMC@NLO, Pythia8 and Delphes are separate
projects with their own licenses and are not included here.

## Author

Oguzhan Kaya, Bolu Abant Izzet Baysal University
