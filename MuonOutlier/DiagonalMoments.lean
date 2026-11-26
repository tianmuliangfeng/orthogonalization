import MuonOutlier.SphereGain
import MuonOutlier.SphereEllipsoid
import MuonOutlier.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Reduction of B.2's determinant lower bound to the inverse-power
integral for a positive diagonal spectrum in its input singular basis. -/
namespace MuonOutlier.DiagonalMoments
open MeasureTheory SphereGain
open scoped NNReal ENNReal
noncomputable section

variable {n : ℕ} [NeZero n]

def weight (t : Fin n → ℝ) (z : Direction n) : ℝ :=
  ∑ i, (coord i z)^2 / t i

omit [NeZero n] in
theorem weight_pos (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (z : Direction n) :
    0 < weight t z := by
  have h : ∃ i, coord i z ≠ 0 := by
    by_contra! ha
    have := coord_sq_sum z
    simp [ha] at this
  obtain ⟨i, hi⟩ := h
  exact Finset.sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (ht j).le)
    ⟨i, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hi) (ht i)⟩

theorem weighted_mean {μ : Measure (Direction n)} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i, C i i = t i / n)
    {K : ℝ≥0} {f : Direction n → ℝ} (hf : Moments.Feasible μ (fun z i => coord i z) C K f) :
    Integrable (fun z => f z * weight t z) μ ∧ (∫ z, f z * weight t z ∂μ) = 1 := by
  obtain ⟨_, _, _, hm⟩ := hf
  have he : (fun z => f z * weight t z) = fun z => ∑ i, f z * coord i z * coord i z / t i := by
    funext z
    rw [weight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hterm i := (hm i i).1.div_const (t i)
  rw [he]
  constructor
  · exact integrable_finsetSum _ (fun i _ => hterm i)
  · rw [integral_finsetSum _ (fun i _ => hterm i)]
    have hc i : (∫ z, f z * coord i z * coord i z / t i ∂μ) = (n : ℝ)⁻¹ := by
      rw [integral_div, (hm i i).2, hC]
      field_simp [(ht i).ne']
    simp [hc, NeZero.ne n]

theorem cap_lower_from_inverse_power (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : ∀ i, C i i = t i / n)
    (hvolume : (∫ z, weight t z ^ (-((n:ℝ)/2)) ∂uniformSphere n) = Real.sqrt (∏ i, t i)) :
    ENNReal.ofReal (1 / Real.sqrt (∏ i, t i)) ≤
      Moments.cap (uniformSphere n) (fun z i => coord i z) C := by
  apply le_sInf
  rintro _ ⟨K, f, rfl, hf⟩
  obtain ⟨hfw, he⟩ := weighted_mean ht hC hf
  have hw : Continuous (weight t) := by unfold weight; fun_prop
  have hr := hw.rpow_const (p := -((n:ℝ)/2)) (fun z => Or.inl (weight_pos t ht z).ne')
  have hri := hr.integrable_of_hasCompactSupport (μ := uniformSphere n) (HasCompactSupport.of_compactSpace _)
  have hi := hri.bdd_mul hf.1.aestronglyMeasurable (hf.2.1.mono (fun z hz => by
    simpa [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2))
  have h := Moments.determinant_lower_from_integrals (p := (n:ℝ)/2) (by positivity)
    (Filter.Eventually.of_forall (weight_pos t ht)) hf.2.1 hf.1 hfw hri hi hf.2.2.1 he hvolume
  have hdet : 0 < Real.sqrt (∏ i, t i) :=
    Real.sqrt_pos.2 (Finset.prod_pos (fun i _ => ht i))
  simpa using ENNReal.ofReal_le_ofReal ((div_le_iff₀ hdet).2 h)

/-- B.2 lower bound on the canonical sphere in eigenvector coordinates:
the cap is at least the reciprocal square root of the normalized determinant. -/
theorem uniform_determinant_lower (m : ℕ) (t : Fin (m+1) → ℝ) (ht : ∀ i, 0 < t i)
    (C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hC : ∀ i, C i i = t i / ((m+1 : ℕ) : ℝ)) :
    ENNReal.ofReal (1 / Real.sqrt (∏ i, t i)) ≤
      Moments.cap (uniformSphere (m+1)) (fun z i => coord i z) C := by
  apply cap_lower_from_inverse_power t ht C hC
  exact SphereEllipsoid.uniform_diag_inverse_power m t ht

end
end MuonOutlier.DiagonalMoments
