# Exploratory controls on the short schedule

These are additional measurements on the three step-192 pilot models. They reuse the first 16 gradient, 16 calibration and 16 evaluation documents of the long study's second panel. All windows are truncated to 128 next-token targets. The document sets are disjoint. The experiment uses only the last block. These data do not change the two primary step-768 comparisons.

## Reconstruct the statistics

From the experiments directory with Python 3.10 or newer and NumPy, run

~~~sh
python -B pilot_controls/verify.py
~~~

The verifier matches all three checkpoint digests and the panel identity against the archived studies. It checks the direction Gram errors, step proposals and calibration decisions before calling the analysis. The inputs in records are document IDs, per-document losses, calibration records, and numerical checks. To analyze a fresh set of measurements without requiring byte-identical checkpoints, run analyze.py with the new records in a separate copy of this directory. Each percentile interval resamples 16 evaluation document indices together across all fixed seeds, projections, signs and permutations. These are pointwise, exploratory intervals.

## Measure again from a pilot checkpoint

Follow the [training guide](../training/README.md) to prepare the long-study panels and the three short-schedule models. Run the CPU measurement below from the experiments directory for each seed (20261121, 20261122, 20261123), changing the seed in both filenames. The script checks the SHA-256 in the checkpoint's own summary.json and writes only to a new output file. Model weights, optimizer states and raw tokens are not distributed.

~~~sh
python -B pilot_controls/measure.py --checkpoint training/work/pilot/training/seed_20261121/muon/latest.pt --panel training/data/experiments/muon_curvature_threshold/long768_v1/panels/panel_2.json --output fresh/records/seed_20261121.json
~~~

The archived runs used Python 3.10, PyTorch 2.14.1+cpu, six compute threads, one interop thread, deterministic algorithms and the math attention backend. The first eleven blocks use FP32. The last block, RMS normalization, output logits and cross entropy use FP64 with stored rotary coefficients. The matrix is restored after each intervention and baseline losses are rechecked. All runs use two documents per microbatch. Training and CPU measurement environments differ.

For the orientation test, apply two global signed row permutations to each current-gradient polar direction at amplitude 0.01. The key and value projections also use independent permutations inside each of 12 heads with the same output signs as the respective global map. The global and within-head differences use the same unrotated comparison. Their ratio compares those interventions only.

For calibration, the source is either the current gradient or the input to a hypothetical next Nesterov update with the saved exponential moving average. In the second group raw denotes that unfiltered combination. Neither group applies the Newton–Schulz filter. The code equalizes root-mean-square output displacement for a common amplitude on the fitting inputs and interpolates calibration loss at zero and both signs of 0.0025. It tries the minimum of the interpolant on [0, 0.04] and accepts the proposal only on a measured improvement over zero. The held-out losses are measured directly.
