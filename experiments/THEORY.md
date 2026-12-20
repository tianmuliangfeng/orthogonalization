# Numerical tables and figures

Run the following commands from the `experiments` directory with Python 3.12. The calculations run on a CPU. Install the tested Python package versions in a virtual environment.

```sh
python -m pip install -r requirements-figures.txt
python theory/check_table.py
python theory/hinge_check.py
```

| Command | Quantity to compare with the paper |
|---|---|
| `check_table.py` | The seven rows of the matched-shell and Gaussian gain-gap table. At width 256 and slope 16 the gaps are 0.032310237 and 0.039092168. The final column measures disagreement between quadrature orders and numerical residuals. |
| `hinge_check.py` | The appendix table of equal-block update ratios and unrestricted gains on the unit sphere. At width 512 and slope 512 the ratio is 1.34292041 and the gain is 1.00968019. Each row is recomputed with 128 and 192 integration nodes. |

`python theory/shell_check.py` also checks the thin-shell stationarity equations, tail gains and best polar step. `python theory/joint_polar_check.py` checks the flat-spectrum Gaussian example in which the unrestricted and polar gains coincide.

## Redrawing the figures

```sh
python theory/render_figures.py --output-dir generated-figures
```

The script embeds Times New Roman regular and bold from a local font installation. If automatic discovery fails, set `MUON_FIGURE_FONT_DIR` to the directory containing both TrueType font files. The table checks above can run without these fonts.

| Output | Computation and input |
|---|---|
| `radial-transition.pdf` | Gaussian block optimization and polar gains from finite-width quadrature. |
| `threshold_figure.pdf` | Two-band threshold calculations, including checks against independent tail inversion and asymptotic predictions. |
| `frozen-probes-768.pdf` | Final-step estimates with per-seed and simultaneous fixed-seed intervals, read from `data/main-study/checkpoint_contrasts.csv` and `data/main-study/summary.json`. Pass `--data DIRECTORY` to read these two files elsewhere. |

The publication PDFs are also available in [the paper’s figure directory](../reference/figures/). For this release, all three regenerated figures matched the manuscript figures pixel for pixel when rendered at 144 dpi.
