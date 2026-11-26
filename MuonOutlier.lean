import MuonOutlier.ContinuumHalfSequence
import MuonOutlier.DirectionalCriterionExample
import MuonOutlier.DirectionalBlockStability
import MuonOutlier.DirectionalRotation
import MuonOutlier.DirectionalGapBound
import MuonOutlier.CheckpointIdentities
import MuonOutlier.Spectrum
import MuonOutlier.LogRate
import MuonOutlier.Consequences
import MuonOutlier.Geometry
import MuonOutlier.Moments
import MuonOutlier.BlockDual
import MuonOutlier.GaussianKKT
import MuonOutlier.Shell
import MuonOutlier.SphereGain
import MuonOutlier.TwoBlock
import MuonOutlier.SphereCap
import MuonOutlier.DiagonalMoments
import MuonOutlier.SphereEllipsoid
import MuonOutlier.RadialMoments
import MuonOutlier.PenaltyLimits
import MuonOutlier.Halfspace
import MuonOutlier.HalfspaceCap
import MuonOutlier.HalfspaceWitness
import MuonOutlier.MatrixTests
import MuonOutlier.DensityBridge
import MuonOutlier.SphereRotation
import MuonOutlier.BlockProbability
import MuonOutlier.RankDeficient
import MuonOutlier.Selector
import MuonOutlier.GaussianSquares
import MuonOutlier.GammaSums
import MuonOutlier.GaussianRecovery
import MuonOutlier.GaussianNear
import MuonOutlier.SignProbability
import MuonOutlier.OutlierThreshold
import MuonOutlier.OutlierOptimality
import MuonOutlier.AngularProbability
import MuonOutlier.SpectralBlockLaw
import MuonOutlier.BinaryOptimum
import MuonOutlier.BlockSymmetry
import MuonOutlier.GaussianOptimum
import MuonOutlier.AngularOptimumLimit
import MuonOutlier.DeterminantUpperSpectral
import MuonOutlier.SpectralMatrixCorollaries
import MuonOutlier.MatchedMatrixLimit
import MuonOutlier.QuadraticSmallBallCap
import MuonOutlier.UniformSharpExamples
import MuonOutlier.GaussianSuperexpLimit
import MuonOutlier.BetaMatrixThreshold
import MuonOutlier.BetaProposition
import MuonOutlier.SpechtAsymptotic
import MuonOutlier.ModerateAsymptotic
import MuonOutlier.ContinuumShell
import MuonOutlier.SampleMedianMatrix
import MuonOutlier.BetaTailBounds
import MuonOutlier.ModerateUpper
import MuonOutlier.ModerateMatrixLower
import MuonOutlier.ContinuumGaussianLimit
import MuonOutlier.ContinuumGaussianStrict
import MuonOutlier.BetaExactCorrection
import MuonOutlier.BetaFixedMatrix
import MuonOutlier.BetaRemainders
import MuonOutlier.BinaryInterpolation
import MuonOutlier.BlockNormIdentity
import MuonOutlier.CapConvex
import MuonOutlier.ChiMeanExpansion
import MuonOutlier.ConditionedLogRate
import MuonOutlier.CramerDepth
import MuonOutlier.EqualBlockCritical
import MuonOutlier.GaussianScaleRatios
import MuonOutlier.GaussianUniformity
import MuonOutlier.GeometryExamples
import MuonOutlier.OutlierExtras
import MuonOutlier.PhysicalStationarityScores
import MuonOutlier.PowerGaussianLimit
import MuonOutlier.PowerPolarGradient
import MuonOutlier.PowerSphereRay
import MuonOutlier.QuadraticEndpoint
import MuonOutlier.RankOptimal
import MuonOutlier.RepeatedSample
import MuonOutlier.SelectorSupport
import MuonOutlier.SpechtExtreme
import MuonOutlier.SpechtSpike
import MuonOutlier.ZonoidDepth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Entry point. The earlier conditional reductions remain below;
`single_outlier_separation` proves both parts of equation (3)
directly for the canonical spherical hinge objective. -/

namespace MuonOutlier

open Filter
open scoped Topology

noncomputable def outlier (γ : ℝ) (m : ℕ) : ℝ := Real.exp (-γ * ((m : ℝ) + 1))

noncomputable def diagonalMatrix (γ : ℝ) (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.diagonal (Spectrum.values m (outlier γ m))

theorem diagonal_det_eq (γ : ℝ) (m : ℕ) :
    (diagonalMatrix γ m).det = LogRate.detValue γ m :=
  Spectrum.det_diagonal_values m (outlier γ m)

theorem diagonal_det_pos {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (hm : 0 < m) :
    0 < (diagonalMatrix γ m).det := by
  have hx : outlier γ m ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (by positivity))
  unfold diagonalMatrix
  rw [Matrix.det_diagonal]
  exact Finset.prod_pos (fun i _ =>
    Spectrum.values_pos m hm _ (Real.exp_pos _) hx i)

theorem diagonal_det_rate {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun m : ℕ => -Real.log (diagonalMatrix γ m).det / (2 * ((m : ℝ) + 1)))
      atTop (𝓝 (γ / 2)) := by
  simpa only [diagonal_det_eq] using LogRate.tendsto_negLog_detValue hγ

/-- The finite-width uniform comparison in Theorem 3.1 suffices for the exact exponent.
The comparison is an input; K represents the normalized critical slope. -/
theorem outlier_threshold_rate {γ : ℝ} (hγ : 0 ≤ γ) {K : ℕ → ℝ}
    (hcompare : ∀ᶠ m : ℕ in atTop,
      1 ≤ K m * Real.sqrt (diagonalMatrix γ m).det ∧
      K m * Real.sqrt (diagonalMatrix γ m).det ≤ 500 * ((m : ℝ) + 1)) :
    Tendsto (fun m : ℕ => Real.log (K m) / ((m : ℝ) + 1)) atTop (𝓝 (γ / 2)) := by
  apply Consequences.threshold_rate (diagonal_det_rate hγ)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hcompare] with m hm hb
  have hd := diagonal_det_pos hγ hm
  have hK : 0 < K m := by
    by_contra! hn
    have hz := mul_nonpos_of_nonpos_of_nonneg hn (Real.sqrt_nonneg (diagonalMatrix γ m).det)
    linarith [hb.1]
  exact ⟨hK, hd, hb⟩

/-- Vanishing gain gap under the stated finite-width stability estimate. -/
theorem outlier_gain_gap_rate {γ : ℝ} {V : ℕ → ℝ}
    (hgap : ∀ᶠ m : ℕ in atTop, 0 ≤ V m - 1 ∧
      V m - 1 ≤ Real.sqrt (2 * Real.pi) * (1 - outlier γ m) / Real.sqrt m) :
    Tendsto (fun m => V m - 1) atTop (𝓝 0) := by
  apply Consequences.gain_gap_tendsto_zero (C := Real.sqrt (2 * Real.pi))
  filter_upwards [hgap] with m hm
  have hx : 0 < outlier γ m := Real.exp_pos _
  have hc := Real.sqrt_nonneg (2 * Real.pi)
  have hu : Real.sqrt (2 * Real.pi) * (1 - outlier γ m) ≤ Real.sqrt (2 * Real.pi) := by
    nlinarith [mul_nonneg hc hx.le]
  exact ⟨hm.1, hm.2.trans (div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _))⟩

/-- Equation (3). Width is n=m+1. Both quantities use the same gradient
spectrum and the same singular frames at every width. The left quantity
is a critical slope; the gain gap on the right is evaluated at B=n. -/
theorem single_outlier_separation {Y : ℕ → Type*} [∀ m, NormedAddCommGroup (Y m)]
    [∀ m, InnerProductSpace ℝ (Y m)] (P : ∀ m, Fin (m+1) → Y m)
    (hP : ∀ m, Orthonormal ℝ (P m)) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun m : ℕ => Real.log (OutlierOptimality.critical
      (Spectrum.values m (outlier γ m)) (P m)) / ((m:ℝ)+1)) atTop (𝓝 (γ/2)) ∧
    Asymptotics.IsBigO atTop (fun m => SphereGain.outlierGap m γ (P m))
      (fun m : ℕ => 1 / Real.sqrt ((m+1 : ℕ) : ℝ)) :=
  ⟨OutlierOptimality.critical_rate P hP hγ, SphereGain.uniform_outlier_gap_bigO γ hγ P hP⟩

end MuonOutlier
