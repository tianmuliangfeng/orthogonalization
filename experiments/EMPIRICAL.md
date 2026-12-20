# Reproducing the frozen-checkpoint experiments

Section 5 and Appendix L compare one update at a time from a frozen model. The main study uses three fixed training seeds, three saved stages (192, 576 and 768 updates), two document panels and six key/value matrices. Each of the 108 matrix fits includes the chosen step, the full calibration grid, held-out losses and rotation measurements. The separate 192-step pilot includes its original and extended grids for three seeds.

## Run the CPU analysis

Use Python 3.10 or newer and NumPy. From the `experiments` directory run

```sh
python -m pip install numpy
python -B empirical/verify.py
```

The verifier recomputes eight main-study CSV tables and one JSON summary, four CSV tables and one JSON summary for each pilot grid, and the final-step loss decomposition. It uses temporary output directories. The CSV and JSON comparisons allow floating-point roundoff across NumPy and BLAS versions. The descriptive diagnostics must agree at the displayed precision. To retain all main-study tables or inspect individual analyses, run

```sh
python -B empirical/analyze_main.py --output results/main-study
python -B empirical/endpoint_diagnostics.py data/measurements/runs
python -B empirical/analyze_pilot.py --input data/pilot/primary --output results/pilot-primary --expect-seeds 20261121 20261122 20261123 --expect-matrices 6
```

For the extended pilot grid, use `data/pilot/small-steps` as the input and a separate output directory. Single-threaded BLAS can speed up the main study's many small matrix products. The verifier sets the OpenBLAS and MKL thread counts for its subprocesses.

To analyze a fresh run made with the registered design and the default locations in the [training guide](training/README.md), use `python -B empirical/analyze_main.py --runs training/work/long/runs --output results/rerun`. The analyzer reads the matching checkpoint receipts from the sibling `training/work/long/training` directory.

## How to read the results

At step 768 the mean two-block gain minus polar gain is **−8.63** with simultaneous 95% interval **[−13.91, −3.35]**. The rotated minus original even cost at amplitude 0.01 is **−26.78 [−27.49, −26.08]**. These numbers are in millionths of a nat per predicted token. Output CSV and JSON values use nats per predicted token. A negative gain difference favors polar. A negative rotation difference means that rotation reduced the measured even cost.

| Paper result | Input and output |
|---|---|
| Main endpoints and joint intervals | [Measured layer records](data/measurements/runs/) and [registered design](data/measurements/design.json) feed the [main analysis](empirical/analyze_main.py). The two joint intervals are in [summary.json](data/main-study/summary.json). |
| Changes across checkpoints and variation across seeds | [Checkpoint contrasts](data/main-study/checkpoint_contrasts.csv), [paired stage changes](data/main-study/paired_stage_changes.csv) and [seed dispersion](data/main-study/seed_dispersion.csv) use the same training trajectories and panel order. |
| Held-out gains, first-order term and remainder in Section 5 | [Endpoint diagnostics](empirical/endpoint_diagnostics.py) uses the 36 final-step fits and the measured directional derivatives. [Reference values](empirical/endpoint-diagnostics.txt) include same-step and different-step comparisons and finite-difference curvature checks. |
| Cross-panel effects, rotations and chosen grid points in Appendix L | [Crossed evaluation](data/main-study/crossed_evaluation.csv) records both fit and evaluation panels. [Rotation contrasts](data/main-study/rotations.csv) identify matrix, amplitude and permutation. [Selection](data/main-study/selection.csv) gives chosen amplitudes, whose indices follow the ascending registered grid. [Matrix contrasts](data/main-study/matrix_contrasts.csv) and [cell counts](data/main-study/cell_summary.csv) retain the constituent fits. |
| Earlier short-schedule pilot | [Original-grid](data/pilot/tables/primary/) and [extended-grid](data/pilot/tables/small-steps/) summaries record per-seed paired effects, geometry and rotation bands. Pilot seeds have independent document panels. Their 192-step schedule decays to its endpoint at step 192. The main study's learning-rate schedule continues through step 768. |

For each main-study panel, sets A, B and C contain 32 gradient, 64 calibration and 128 evaluation documents. The calibration rule chooses the lowest mean loss on B, taking the smaller amplitude in a tie. The main analysis checks that choice against the per-document grid measurements. Within each panel it draws 10,000 common resamples of held-out document indices using PCG64 with seed 11781. A resampled index is shared across matrices, directions, seeds and stages for that panel. The two endpoint intervals use the joint maximum of the absolute centered, standardized draws. The inferences condition on the three trained models and fitted steps. The pilot uses 5,000 document resamples separately for each seed.

[Document panels](data/measurements/document-panels.json) contain the ordered document identifiers for matching repeated measurements. The measurement data provide scalar statistics, document losses and opaque identifiers. CPU reanalysis starts at those measurements and requires neither training text nor checkpoint weights. The design and per-cell receipts preserve the settings used to collect the data. The main analysis validates the original record identities, the checkpoint and panel identifiers and the calibration and evaluation pairing.

## Additional comparisons

Run these checks from `experiments/` with the same Python environment.

~~~sh
python -B empirical/step768_contrasts.py
python -B pilot_controls/verify.py
~~~

The [first script](empirical/step768_contrasts.py) pairs the step-768 losses in Table 4, including polar versus raw gradient, and recovers the fixed-amplitude and crossed-panel diagnostics. The [second](pilot_controls/README.md) checks the exploratory short-schedule controls in Appendix L.5. The latter use different checkpoints from the primary study.

The [transfer calculation](TRANSFER.md) recomputes Table 10 from the archived measurements. The [independent frozen-model check](block_probe/README.md) provides the data and commands for Appendix L.7. The [quadratic checks](theory/check_orbits.py) enumerate small cases for Appendix A.2.
