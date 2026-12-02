# Reproducing the paper

To check the two primary checkpoint comparisons, run the following from this directory with Python 3.10 or later. This path uses the measurements distributed in the repository and runs on a CPU.

```sh
python -m pip install numpy
python -B empirical/verify.py
```

The verifier also checks the three-stage analysis, the independent pilot, and the endpoint loss decomposition. The two columns of the paper's matched-radius numerical table use a separate quadrature calculation.

| Directory | Contents and instructions |
|---|---|
| [theory/](theory/) and [figures/](figures/) | Finite-width solvers, numerical checks, and figure generation. See [Numerical tables and figures](THEORY.md). |
| [empirical/](empirical/) and [data/](data/) | Per-fit measurements, step calibration, paired document bootstrap, and reference outputs. See [Reproducing the frozen-checkpoint experiments](EMPIRICAL.md). |
| [training/](training/) | Input preparation, model training, and collection of the loss and rotation measurements. See the [training and measurement guide](training/README.md) for external data and hardware requirements. |
