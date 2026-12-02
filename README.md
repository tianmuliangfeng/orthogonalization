# Gradient Orthogonalization: Optimality Thresholds and One-Step Gain Gaps

This repository contains the Lean proofs, numerical calculations, and frozen-checkpoint experiments for the paper. [Anonymous paper (PDF)](reference/paper.pdf)

| To reproduce a result | Start here |
|---|---|
| Check a theorem and its hypotheses | The [proof index](audit/coverage.md) maps all 24 numbered results to their Lean declarations. Build instructions are below. |
| Recompute a numerical table or redraw a figure | The [numerical guide](experiments/THEORY.md) gives the CPU commands, quadrature checks, and font requirements. |
| Recompute the checkpoint comparisons | The [empirical guide](experiments/EMPIRICAL.md) starts from the recorded measurements and reconstructs the paired estimates and intervals. |
| Inspect how the measurements were collected | The [training and measurement guide](experiments/training/README.md) describes the model, data inputs, checkpoint selection, and interventions. |

At the prespecified endpoint (step 768), polar minus two-block loss was −8.63 micro-nats per token, with a simultaneous 95% interval of [−13.91, −3.35]. The rotated minus original even cost was −26.78 [−27.49, −26.08] in the same units. These are single-matrix interventions on three fixed training runs. The intervals resample evaluation documents and condition on those runs.

## The two questions

**When is a prescribed polar step globally optimal?** On the unit sphere, let $`S=(G^{\mathsf T}G)^{1/2}`$ and write $`\tau`$ for its trace. Set $`C=S/\tau`$. The density cost $`K(C)`$ is the least essential upper bound on a nonnegative density of mean one whose weighted second moment is $`C`$. At a kink with zero left slope, the least right slope that makes the prescribed polar step optimal over all rectangular updates is $`B_{\min}=\tau K(C)`$. For a positive definite target of trace one in dimension $`n\ge 2`$, set $`T=nC`$ and $`F=\lVert T-I_n\rVert_F`$. Theorem 3.1 gives absolute positive constants $`c_0,C_0`$ such that

```math
c_0(1+F)\;\le\;K(C)\sqrt{\det T}\;\le\;C_0(1+F).
```

The density at the finite threshold exists. The same measurable multiplier realizes every entry of the moment matrix. [Critical slope bounds](MuonOutlier/UniformMatrixCap.lean) · [Optimality at the threshold](MuonOutlier/CriticalRightSlope.lean) · [Attainment](MuonOutlier/CapAttainment.lean)

**How much gain is lost after choosing the best polar step length?** Let $`\Delta_n`$ be the optimal gain over all updates minus the optimal gain on the polar ray. Consider the unit-sphere example with nuclear norm one, one normalized singular value $`e^{-\gamma n}`$ for fixed $`\gamma>0`$, and the other normalized singular values equal. For the gap, use the hinge budget $`B_n=n`$. The same gradient sequence satisfies both conclusions

```math
\lim_{n\to\infty}\frac{\log B_{\min}}{n}=\frac{\gamma}{2},\qquad \Delta_n=O(n^{-1/2}).
```

Theorem 4.1 gives a different behavior for fixed macroscopic blocks with nonflat limiting nuclear shares. A thin shell and normalized Gaussian inputs can have exactly the same first two radial moments at each sufficiently large width. The shell gap vanishes at and above its entropy threshold. The Gaussian gap stays strictly positive at every finite positive exponential budget rate. [Single-outlier example](MuonOutlier.lean) · [Matched-radius theorem](MuonOutlier/MatchedMatrixLimit.lean)

Appendix A allows the output curvature to depend on the input direction. Proposition A.1 gives the resulting stationarity criterion. Proposition A.2 gives necessary and sufficient conditions for a zero limiting gain gap under blockwise curvature on the sphere, the matched shell and the normalized Gaussian. Theorem I.1 also covers limiting spectra that vanish on a set of positive measure. Section 5 and Appendix L report measurements from three language-model runs. [Directional stationarity](MuonOutlier/DirectionalCriterionPhysical.lean) · [Directional gain gaps](MuonOutlier/DirectionalFinal.lean) · [Limiting spectra](MuonOutlier/ContinuumFinal.lean) · [Checkpoint identities](MuonOutlier/CheckpointIdentities.lean)

## Reading the proofs

| Question | Proof entry |
|---|---|
| How does a kink give a condition on all matrix entries? | [Selector criterion](MuonOutlier/SelectorCriterion.lean) and [directional support formula](MuonOutlier/SelectorSupport.lean) |
| Where do the determinant bounds come from? | [Density model](MuonOutlier/Moments.lean), [ellipsoidal integral](MuonOutlier/SphereEllipsoid.lean), [diagonal moments](MuonOutlier/DiagonalMoments.lean), [rotation to general matrices](MuonOutlier/SphereRotation.lean), and [halfspace comparison](MuonOutlier/HalfspaceCap.lean) |
| What changes when the input radius varies? | [Block matrix limits](MuonOutlier/SpectralMatrixLimit.lean), [Gaussian block large deviations](MuonOutlier/BlockProbability.lean), [near-optimal scales](MuonOutlier/GaussianNear.lean), and [large-budget asymptotics](MuonOutlier/SpectralMatrixCorollaries.lean) |
| Which limiting spectra and ranks are covered? | [Continuum spectrum theorem](MuonOutlier/ContinuumFinal.lean) and [rank-deficient polar optimality](MuonOutlier/RankOptimal.lean) |
| When can a finite sample support a prescribed step? | [Convex weights](MuonOutlier/Geometry.lean) and [median sample size for independent directions](MuonOutlier/SampleMedianMatrix.lean) |

The [proof index](audit/coverage.md) links each original statement to its Lean declaration and records assumptions, constants, and the order of limits. The [compiler report](audit/compiler.txt) contains the checked types and per-declaration axiom results. In a fresh environment containing only external dependencies, the Lean kernel checked all 3,626 project constants across 256 modules, including the 1,342 theorem and lemma declarations in the sources. The [dependency list](audit/dependencies.txt) names the constants used in each declaration and its proof. All proof modules are reachable from the [library entry point](MuonOutlier.lean).

## Reproducing the check

Install elan, Git, and Python 3. The [toolchain file](lean-toolchain) selects Lean 4.35.0-rc2, and the [Lake configuration](lakefile.toml) pins mathlib. From the artifact root, run

```sh
lake update
lake exe cache get
lake build
lake env python scripts/verify.py --report audit/compiler.txt
```

The [audit script](scripts/verify.py) compiles the project sources in an empty temporary directory, checks each theorem type and proof body, and rejects disallowed proof constructs. It queries Lean for transitive axiom use and records direct dependencies, including those of private helpers. The three foundational axioms used by these proofs are `propext`, `Classical.choice`, and `Quot.sound`.

The quadrature tables report numerical evaluations. Their stationarity equations and analytic limits are included in the formalization. Appendix H explicitly leaves open the subleading coefficient of the relative gap when width and budget grow jointly.
