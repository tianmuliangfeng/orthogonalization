import MuonOutlier.ModerateGaps

/-! The width is indexed by m+1, so the input space is always nonempty. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real MatchedMatrix GaussianDirection MatrixBlockObjective
open SpectralSequence SpectralMatrixLimit Filter Asymptotics
open scoped BigOperators Topology Asymptotics
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J]

/-- The bound is uniform over the mass vector. The error tends to zero when
the log budget is sublinear, without requiring a convergence rate for the spectrum. -/
theorem moderate_gap {F : ℕ → Type*} [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)]
    (sphere : Bool) (L : ∀ m : ℕ, Layout J (m+1)) (P : ∀ m : ℕ, Fin (m+1) → F m)
    (hP : ∀ m, Orthonormal ℝ (P m)) {δ : ℝ} (hδ : 0<δ)
    (hθ : ∀ᶠ m in atTop, ∀ j, δ ≤ fraction (L m) j)
    (hs : ∀ᶠ m in atTop, ∑ j, share (L m) j = 1)
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hlog : Tendsto (fun m => log (B m) / ((m+1:ℕ):ℝ)) atTop (𝓝 0)) :
    let V m := free (chosenLaw sphere (m+1)) (chosenScale sphere (m+1)) (B m) (L m) (P m)
    let W m := polar (chosenLaw sphere (m+1)) (chosenScale sphere (m+1)) (B m) (L m) (P m)
    let diff m := ((V m).toReal-(W m).toReal)-(coefficient (L m)-1)
    (diff =O[atTop] (fun m => sqrt (log (B m)/((m+1:ℕ):ℝ)))) ∧ Tendsto diff atTop (𝓝 0) := by
  dsimp only
  let D := 1+(sqrt δ)⁻¹
  let E := 2/δ+2
  have hn : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h1 := (Real.tendsto_log_atTop.comp hB).eventually_ge_atTop 1
  have h2 := (hn.const_mul_atTop hδ).eventually_ge_atTop 4
  have Hbound : (fun m => ((free (chosenLaw sphere (m+1)) (chosenScale sphere (m+1)) (B m) (L m) (P m)).toReal-(polar (chosenLaw sphere (m+1)) (chosenScale sphere (m+1)) (B m) (L m) (P m)).toReal)-(coefficient (L m)-1)) =O[atTop] (fun m => sqrt (log (B m)/((m+1:ℕ):ℝ))) := by
    apply IsBigO.of_bound (2*(D*(2*D+2*E+2)))
    filter_upwards [hn.eventually_ge_atTop 4, h2, h1, hB.eventually_gt_atTop 0,
      hB.eventually_ge_atTop (2*D), hθ, hs] with m hm hδm hlogm hpos hbudget hf hmass
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using
      current_gap sphere (L m) (P m) (hP m) hδ hf hmass hm hδm hlogm hpos hbudget
  refine ⟨Hbound, Hbound.trans_tendsto ?_⟩
  have H := (Real.continuous_sqrt.tendsto 0).comp hlog
  simpa only [Function.comp_def, Real.sqrt_zero] using H

end
end MuonOutlier.Moderate
