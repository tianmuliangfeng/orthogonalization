# Predicting even costs on other layers and documents

This exploratory analysis was designed after the main-study summaries were available. It leaves the two prespecified estimates and their joint interval unchanged. All three stages here come from the 768-step training runs.

With Python 3.10 or newer and NumPy, run from the `experiments/` directory.

~~~sh
python -B empirical/orientation_transfer.py
~~~

A copy outside this directory can use `--empirical-dir /path/to/experiments/empirical` instead. The only inputs are the archived design, document identities and individual measurements. The script validates all 108 record hashes and identities, plus the disjointness and ordering of the three document sets in each of the two panels.

## Prediction rule

At step 768, a target is a fixed training seed, document panel, block, key or value projection, and one signed permutation. There are 36 fits, each paired with two permutations. For each intervention, the even cost is the mean of the two losses at opposite signs, minus baseline loss. Write $x$ and $y$ for the original and permuted even costs on 128 evaluation documents (set $C$), each expressed as a panel mean in micro-nats per predicted token.

1. Take $h=0.0025$. For the target matrix measure only the original polar even cost on the 64 calibration documents (set $B$) at $h$. Multiply this value by $(t/h)^2$ to obtain $q$.
2. For that target retain the two earlier stages (192 and 576), both other training seeds, the opposite document panel, both other blocks and both key and value projections. Use only the other permutation. This gives $2\cdot2\cdot1\cdot2\cdot2=16$ source fits. On the source evaluation documents at $h$, set $\rho$ equal to the sum of the 16 permuted costs divided by the sum of the 16 original costs.
3. Predict $(x,y)$ by $(q,\rho q)$. The prediction sees neither the target evaluation documents nor any rotated cost on the target matrix. It uses the original-direction calibration measurement on that matrix. Across targets $\rho$ ranges from 0.0726 to 0.1052.

Pooling takes place before division. An earlier version averaged 16 separate ratios. A single small denominator changed sign in one of the 10,000 document resamples. Pooling avoids that instability. At $t=0.01$ the original mean-of-ratios rule had observed mean absolute error 1.642 and the pooled rule gives 1.653.

## Results and controls

Evaluate a prediction $(u,v)$ by $(|x-u|+|y-v|)/2$. For every common prediction $u=v$, the triangle inequality gives a minimum of $|x-y|/2$, attainable with hindsight. This lower bound even allows a different common prediction for every target pair. The comparison with $(q,0)$ checks how much estimating the positive residual on the permuted direction contributes.

| Amplitude $t$ | Best common value with hindsight | $(q,0)$ | $(q,\rho q)$ | Mean absolute error in predicting $y-x$ by $(\rho-1)q$ |
|---|---:|---:|---:|---:|
| 0.0025 | 0.839 | 0.185 | 0.104 | 0.179 |
| 0.01 | 13.392 | 2.973 | 1.653 | 2.912 |
| 0.04 | 214.520 | 47.397 | 26.282 | 46.017 |

At $t=0.01$ the prediction improved on both controls for all 72 pairs. Mean absolute errors of the prediction were 4.169, 0.514 and 0.277 in blocks 0, 5 and 11. The corresponding common-prediction minima were 33.777, 5.370 and 1.029. The pairs share documents and models. The count of wins does not represent independent trials.

As a further check we scored each document individually before averaging, allowing separate common predictions for every document. At $t=0.01$ the best common value had error 13.452, the zero-rotated control 5.876, and the transfer rule 4.645. On this measure 68 of 72 pairs improved on the common minimum, 72 of 72 on the zero-rotated control.

## Uncertainty and scope

Each of 10,000 resamples (seed 11781) draws 128 evaluation indices with replacement independently within each panel. All stages, seeds, blocks, orientations and amplitudes share the indices of a given panel. The panels exchange source and target roles across folds. Each resample recomputes the source ratios and the target scores together. The document sets $A,B$ and training runs remain fixed. The pointwise 2.5th and 97.5th percentiles for paired improvements over the common and zero-rotated controls at $t=0.01$ are [11.12, 12.08] and [1.12, 1.45] on the panel-mean measure, and [8.37, 9.19] and [1.04, 1.37] on the document measure.

The rule distinguishes the original polar direction from the class of signed permutations. It neither learns a curvature matrix nor predicts arbitrary rotations, a best optimizer, or training speed. Its estimates are conditional on the available fits. No adjustment covers exploration of predictors after observing the original results.
