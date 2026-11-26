import MuonOutlier.FiniteStationarity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

namespace MuonOutlier.FiniteStationarity
open MeasureTheory Real Filter Set WithLp
open scoped BigOperators Topology
noncomputable section
variable {J Ω : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]

def weighted (u x : J → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun i => sqrt (u i)*x i)

def radius (u x : J → ℝ) := ‖weighted u x‖

omit [DecidableEq J] in
theorem radius_sq (u x : J → ℝ) (hu : ∀ i, 0≤u i) :
    (radius u x)^2 = ∑ i, u i*(x i)^2 := by
  rw [radius,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change (sqrt (u i)*x i)^2 = _
  rw [mul_pow,sq_sqrt (hu i)]

omit [DecidableEq J] in
theorem weighted_norm_le (u x : J → ℝ) (hu : ∀ i, u i ∈ Icc 0 1) :
    ‖weighted u x‖ ≤ ‖(toLp 2 x : EuclideanSpace ℝ J)‖ := by
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_right (hu i).2 (sq_nonneg (x i))
  simp only [one_mul] at H
  have ht := radius_sq u x (fun i => (hu i).1)
  rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 x)] at H
  change radius u x ≤ _
  nlinarith [norm_nonneg (toLp 2 x : EuclideanSpace ℝ J)]

def weightBasis (u : J → ℝ) (j : J) : EuclideanSpace ℝ J := PiLp.single 2 j (sqrt (u j))

theorem scaled_slope (u x : J → ℝ) (j : J) {r : ℝ} (hr : 0≤r) (hu : 0≤u j) :
    slope (r • weighted u x) (r • weightBasis u j) =
      x j * (if 1<r*radius u x then r*u j/radius u x else 0) := by
  unfold slope
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  change (if 1 < r*radius u x then _ else _) = _
  split_ifs with h
  · have hr0 : r≠0 := by intro hz; norm_num [hz] at h
    have hs : radius u x≠0 := by intro hz; norm_num [hz] at h
    have H : inner ℝ (weighted u x) (weightBasis u j) = u j*x j := by
      change inner ℝ (weighted u x) (EuclideanSpace.single j (sqrt (u j))) = _
      rw [EuclideanSpace.inner_single_right]
      change sqrt (u j)*(sqrt (u j)*x j)=_
      rw [←mul_assoc,←sq,sq_sqrt hu]
    simp only [real_inner_smul_left,real_inner_smul_right,H]
    change r*(r*(u j*x j))/(r*radius u x)=_
    field_simp
  · simp

theorem coordinate_equation (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → J → ℝ)
    (R : Ω → ℝ) (hU : ∀ j, Measurable (fun z => U z j))
    (hu : ∀ᵐ z ∂μ, ∀ j, U z j ∈ Icc 0 1)
    (hR : Measurable R) (hRi : Integrable R μ) (hR0 : ∀ᵐ z ∂μ, 0≤R z)
    (x : J → ℝ) (j : J) (hk : ∀ᵐ z ∂μ, R z * radius (U z) x ≠ 1) {s B : ℝ}
    (hmax : IsLocalMax (fun t : ℝ => t*s-B*∫ z,
      hingeLine (R z • weighted (U z) x) (R z • weightBasis (U z) j) t ∂μ) 0) :
    s = B*x j*∫ z, (if 1<R z*radius (U z) x then R z*U z j/radius (U z) x else 0) ∂μ := by
  let A z := R z • weighted (U z) x
  let V z := R z • weightBasis (U z) j
  have ha : Measurable A := by
    apply hR.smul
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact measurable_pi_iff.mpr fun i => ((hU i).sqrt).mul_const _
  have hv : Measurable V := by
    apply hR.smul
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i=j
    · subst i; simpa [Pi.single_apply] using (hU j).sqrt
    · simp [h]
  have hai : Integrable (fun z => ‖A z‖) μ := by
    apply (hRi.norm.mul_const ‖(toLp 2 x : EuclideanSpace ℝ J)‖).mono' ha.norm.aestronglyMeasurable
    filter_upwards [hu] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _),show ‖A z‖ = ‖R z‖*‖weighted (U z) x‖ from norm_smul _ _]
    exact mul_le_mul_of_nonneg_left (weighted_norm_le _ _ hz) (norm_nonneg _)
  have hvi : Integrable (fun z => ‖V z‖) μ := by
    apply hRi.norm.mono' hv.norm.aestronglyMeasurable
    filter_upwards [hu] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖R z • (PiLp.single 2 j (sqrt (U z j)) : EuclideanSpace ℝ J)‖ ≤ _
    rw [norm_smul,PiLp.norm_single,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sqrt_le_one.mpr (hz j).2)
  have hn : ∀ᵐ z ∂μ, ‖A z‖ ≠ 1 := by
    filter_upwards [hR0,hk] with z hz h
    simpa only [A,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz,radius] using h
  have hder := (expected_derivative μ A V ha hv hai hvi hn).2
  have hlin : HasDerivAt (fun t : ℝ => t*s) s 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const s
  have he := ((hlin.sub (hder.const_mul B)).deriv).symm.trans hmax.deriv_eq_zero
  have hh := integral_congr_ae ((hR0.and hu).mono (fun z hz => scaled_slope (U z) x j hz.1 (hz.2 j).1))
  change (∫ z, slope (A z) (V z) ∂μ) = _ at hh
  rw [hh,integral_const_mul] at he
  linarith

end
end MuonOutlier.FiniteStationarity
