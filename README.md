# Gradient Orthogonalization: Optimality Thresholds and One-Step Gain Gaps

**Sixian Zeng** · Qiuzhen College, Tsinghua University · [Paper and abstract](https://tianmuliangfeng.github.io/papers/orthogonalization/) · [BibTeX](https://tianmuliangfeng.github.io/papers/orthogonalization/orthogonalization.bib)

[arXiv:2611.35745](https://arxiv.org/abs/2611.35745) · [Paper PDF](reference/paper.pdf) · [LaTeX source](reference/main.tex) · [Lean proof index](audit/coverage.md) · [Experiments](experiments/README.md)

Gradient orthogonalization gives every singular direction the same step length. When is that restriction optimal, and how much can it cost in a single step? A single weak singular direction can make the threshold for exact optimality grow exponentially even as the gain lost by using a common step tends to zero.

This repository accompanies the v2 manuscript. It contains the mathematical proofs, numerical solvers, training and measurement code, and the recorded losses used for the paper's comparisons.

## Find a result

| Paper | Code and evidence |
|---|---|
| Theorem 3.1 · Critical slope | [Spectral bounds](MuonOutlier/UniformMatrixCap.lean), [threshold](MuonOutlier/CriticalRightSlope.lean), [attainment](MuonOutlier/CapAttainment.lean) |
| Section 3.1 and Theorem 4.1 · Gain gaps | [Single weak direction](MuonOutlier.lean), [matched radial moments](MuonOutlier/MatchedMatrixLimit.lean), [numerical tables and figures](experiments/THEORY.md) |
| Section 5 · Frozen Transformer layers | [Recorded measurements and analysis](experiments/EMPIRICAL.md), [training and data preparation](experiments/training/README.md) |
| Appendix A.2 · Limits of orthogonal probes | [Mathematical argument](reference/model-appendix.tex), [small-dimensional checks](experiments/theory/check_orbits.py) |
| Appendix L · Additional experiments | [Short-schedule controls](experiments/pilot_controls/README.md), [rotation predictions](experiments/TRANSFER.md), [pretrained GPT-2](experiments/block_probe/README.md) |

## Reproduce the main comparisons

Use Python 3.10 or later. The following commands start at the repository root and run on CPU using the included measurements. No training run or model download is needed.

~~~sh
python -m pip install numpy
python -B experiments/empirical/verify.py
python -B experiments/empirical/step768_contrasts.py
~~~

The first script checks the main study, both pilot grids and all 36 final-step fits. The second computes the following paired contrasts at step 768, in micro-nats per token.

| Contrast | Mean | Simultaneous 95% interval |
|---|---:|---:|
| Polar loss minus fixed-ratio two-block loss | −8.63 | [−13.91, −3.35] |
| Rotated minus original even cost at amplitude 0.01 | −26.78 | [−27.49, −26.08] |

The intervals describe variation across evaluation documents conditional on the three training runs and fitted steps. At this endpoint, neither the polar step nor the two-block step showed a clear gain over leaving the weights unchanged.

## Check the Lean proofs

The [proof index](audit/coverage.md) maps 24 numbered mathematical results to their statements and Lean declarations. The [compiler report](audit/compiler.txt) and [dependency list](audit/dependencies.txt) record the checks. Appendix A.2 contains additional unnumbered arguments outside this formalization.

Install [elan](https://github.com/leanprover/elan), Git and Python 3. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) pin Lean and mathlib. Run these commands from the repository root.

~~~sh
lake update
lake exe cache get
lake build
lake env python scripts/verify.py --report audit/compiler.txt
~~~

The [verification script](scripts/verify.py) checks theorem types, proof bodies and transitive axiom use. The numerical calculations and network measurements have separate [Python reproduction instructions](experiments/README.md).

## Build the paper

The [reference directory](reference/) contains the manuscript, bibliography, styles and figures. With a TeX installation that provides pdfLaTeX and BibTeX, run the following from the repository root.

~~~sh
cd reference
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
~~~

## Licenses

| Material | Terms |
|---|---|
| Original code, including Lean proofs | [MIT](LICENSE) |
| Original experimental measurements and derived results | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Covered files and attribution](experiments/DATA-LICENSE.md) |
| Third-party code, dependencies, datasets, models and templates | Their original licenses and notices continue to apply. |

The [paper, LaTeX sources and figures](reference/) are outside both grants. The bundled style and bibliography files retain their original notices.

## Citation

Please cite the [paper](https://arxiv.org/abs/2611.35745) using the BibTeX below or the [citation metadata](CITATION.cff).

~~~bibtex
@misc{zeng2026gradientorthogonalization,
  title         = {Gradient Orthogonalization: Optimality Thresholds and One-Step Gain Gaps},
  author        = {Sixian Zeng},
  year          = {2026},
  eprint        = {2611.35745},
  archivePrefix = {arXiv},
  url           = {https://arxiv.org/abs/2611.35745}
}
~~~
