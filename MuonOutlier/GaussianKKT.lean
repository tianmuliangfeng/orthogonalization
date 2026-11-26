import MuonOutlier.BlockDual

/-! Explicit Gaussian dual minimizer and its unique positive parameter in
equation (20) of Appendix G. This file addresses the finite variational
problem on the rate sublevel. -/

namespace MuonOutlier.BlockDual

open Set
open scoped BigOperators
variable {ι : Type*}

/-- The positive quadratic root in equation (20). -/
noncomputable def kktRoot (θ s : ι → ℝ) (α : ℝ) (i : ι) : ℝ :=
  (θ i + Real.sqrt (θ i^2+4*α*s i^2))/2

theorem kktRoot_properties {θ s : ι → ℝ} {α : ℝ} (hθ : ∀ i, 0 < θ i)
    (hα : 0 ≤ α) (i : ι) :
    θ i ≤ kktRoot θ s α i ∧
    (kktRoot θ s α i)^2 - θ i * kktRoot θ s α i = α*s i^2 := by
  have ha := mul_nonneg hα (sq_nonneg (s i))
  have hr : 0 ≤ θ i^2+4*α*s i^2 := by nlinarith [sq_nonneg (θ i)]
  have hsq := Real.sq_sqrt hr
  have hge := Real.sqrt_le_sqrt (show θ i ^ 2 ≤ θ i^2+4*α*s i^2 by nlinarith)
  rw [Real.sqrt_sq (hθ i).le] at hge
  unfold kktRoot
  constructor <;> nlinarith

theorem kktRoot_zero {θ s : ι → ℝ} (hθ : ∀ i, 0 < θ i) : kktRoot θ s 0 = θ := by
  funext i
  simp [kktRoot, Real.sqrt_sq (hθ i).le]

variable [Fintype ι]

theorem kkt_rate_strict [Nonempty ι] {θ s : ι → ℝ} (hθ : ∀ i, 0 < θ i)
    (hs : ∀ i, 0 < s i) :
    StrictMonoOn (fun α => gaussianRate θ (kktRoot θ s α)) (Ici 0) := by
  intro α hα β _ hab
  have hroot i : kktRoot θ s α i < kktRoot θ s β i := by
    have ha := mul_nonneg hα (sq_nonneg (s i))
    have hb := mul_lt_mul_of_pos_right hab (sq_pos_of_pos (hs i))
    have hrt := Real.sqrt_lt_sqrt
      (show 0 ≤ θ i^2+4*α*s i^2 by nlinarith [sq_nonneg (θ i)])
      (show θ i^2+4*α*s i^2 < θ i^2+4*β*s i^2 by nlinarith)
    unfold kktRoot
    linarith
  apply div_lt_div_of_pos_right _ (by norm_num : (0:ℝ)<2)
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have hlo : 1 ≤ kktRoot θ s α i / θ i :=
    (one_le_div (hθ i)).mpr (kktRoot_properties hθ hα i).1
  have hlt := radialRate_strict hlo (div_lt_div_of_pos_right (hroot i) (hθ i))
  unfold radialRate at hlt
  have heq (a : ℝ) : θ i * (kktRoot θ s a i / θ i) = kktRoot θ s a i := by
    field_simp [(hθ i).ne']
  nlinarith [mul_lt_mul_of_pos_left hlt (hθ i), heq α, heq β]

/-- A positive budget cuts the explicit root curve at exactly one positive
parameter. Continuity gives existence and strict increase gives uniqueness. -/
theorem kkt_parameter_existsUnique [Nonempty ι] {θ s : ι → ℝ} {b : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i) (hb : 0 < b) :
    ∃! α : ℝ, 0 < α ∧ gaussianRate θ (kktRoot θ s α) = b := by
  classical
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  let M := 2*(θ i+2*b)
  let A := (M^2+1)/s i^2
  have hM : 0 < M := by dsimp [M]; linarith [hθ i]
  have hA : 0 < A := div_pos (by positivity) (sq_pos_of_pos (hs i))
  have hAe : A * s i^2 = M^2+1 := by dsimp [A]; field_simp [(hs i).ne']
  have h0 : gaussianRate θ (kktRoot θ s 0) = 0 := by
    rw [kktRoot_zero hθ]
    simp [gaussianRate, fun j => (hθ j).ne']
  have hAhi : b ≤ gaussianRate θ (kktRoot θ s A) := by
    by_contra! hbad
    have hz : kktRoot θ s A ∈ gaussianSet θ b :=
      ⟨fun j => (hθ j).trans_le (kktRoot_properties hθ hA.le j).1, hbad.le⟩
    have hcap : kktRoot θ s A i ≤ M := (gaussian_coordinate_bounds hθ hz i).2
    have hsq := (sq_le_sq₀ (hz.1 i).le hM.le).mpr hcap
    nlinarith [(kktRoot_properties (s := s) hθ hA.le i).2, mul_pos (hθ i) (hz.1 i)]
  have hcont : ContinuousOn (fun a => gaussianRate θ (kktRoot θ s a)) (Icc 0 A) := by
    unfold gaussianRate
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro j _
    have hroot : Continuous (fun a => kktRoot θ s a j) := by
      unfold kktRoot
      fun_prop
    apply ContinuousOn.sub (hroot.continuousOn.sub continuousOn_const)
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (hroot.continuousOn.div_const _)
    intro a ha
    exact (div_pos ((hθ j).trans_le (kktRoot_properties hθ ha.1 j).1) (hθ j)).ne'
  obtain ⟨α, hα, he⟩ := intermediate_value_Icc hA.le hcont
    (show b ∈ Icc (gaussianRate θ (kktRoot θ s 0)) (gaussianRate θ (kktRoot θ s A))
      from ⟨h0.trans_le hb.le, hAhi⟩)
  have hα0 : 0 < α := lt_of_le_of_ne hα.1 (by rintro rfl; linarith)
  exact ⟨α, ⟨hα0, he⟩, fun β hβ =>
    (kkt_rate_strict hθ hs).injOn hβ.1.le hα.1 (hβ.2.trans he.symm)⟩


/-- The coordinate tangent bound is the log inequality applied at `w/z`. -/
theorem gaussian_tangent {θ u w : ℝ} (hθ : 0 < θ) (hu : 0 < u) (hw : 0 < w) :
    (1-θ/u)*(w-u) ≤
      (w-θ-θ*Real.log (w/θ)) - (u-θ-θ*Real.log (u/θ)) := by
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hw hu)) hθ.le
  rw [Real.log_div hw.ne' hu.ne'] at hl
  rw [Real.log_div hw.ne' hθ.ne', Real.log_div hu.ne' hθ.ne']
  have hid : (1-θ/u)*(w-u) = w-u-θ*(w/u-1) := by
    field_simp [hu.ne']
  rw [hid]
  linarith

/-- When the root curve hits the budget, its explicit quadratic equation
converts the rate tangent bound to the dual support inequality. -/
theorem kkt_support {θ s : ι → ℝ} {α b : ℝ}
    (hθ : ∀ i, 0 < θ i) (hα : 0 < α) (hbudget : gaussianRate θ (kktRoot θ s α) = b) :
    ∀ w ∈ gaussianSet θ b, ∑ i, w i * (s i/kktRoot θ s α i)^2 ≤ dualSq s (kktRoot θ s α) := by
  intro w hw
  let u := kktRoot θ s α
  have hu i : 0 < u i := (hθ i).trans_le (kktRoot_properties hθ hα.le i).1
  have hsec i : α*(s i/u i)^2 = 1-θ i/u i := by
    have hquad : (u i)^2 - θ i*u i = α * s i^2 := (kktRoot_properties hθ hα.le i).2
    field_simp [(hu i).ne']
    nlinarith
  have hineq i : α * (w i * (s i/u i)^2 - s i^2/u i) ≤
      (w i-θ i-θ i*Real.log (w i/θ i)) - (u i-θ i-θ i*Real.log (u i/θ i)) := by
    have heq : α * (w i * (s i/u i)^2 - s i^2/u i) = (1-θ i/u i)*(w i-u i) := by
      rw [← hsec i]
      field_simp [(hu i).ne']
    rw [heq]
    exact gaussian_tangent (hθ i) (hu i) (hw.1 i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hineq i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have hwu := hw.2
  unfold gaussianRate at hwu hbudget
  change (∑ i, (u i - θ i - θ i * Real.log (u i / θ i))) / 2 = b at hbudget
  change (∑ i, w i * (s i / u i)^2) ≤ ∑ i, s i^2/u i
  by_contra! h
  linarith [mul_pos hα (sub_pos.mpr h)]

/-- At positive budgets there is a unique positive parameter and its root
vector is the unique minimizing Gaussian energy. This proves the KKT
description for the deterministic dual problem of Theorem G.1. -/
theorem gaussian_kkt [Nonempty ι] {θ s : ι → ℝ} {b : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i) (hb : 0 < b) :
    ∃! α : ℝ, 0 < α ∧ gaussianRate θ (kktRoot θ s α) = b ∧
      kktRoot θ s α ∈ gaussianSet θ b ∧
      IsMinOn (dualSq s) (gaussianSet θ b) (kktRoot θ s α) ∧
      ∀ w ∈ gaussianSet θ b, IsMinOn (dualSq s) (gaussianSet θ b) w → w = kktRoot θ s α := by
  obtain ⟨α, ⟨hα, he⟩, hauniq⟩ := kkt_parameter_existsUnique hθ hs hb
  let u := kktRoot θ s α
  have hu i : 0 < u i := (hθ i).trans_le (kktRoot_properties hθ hα.le i).1
  have hK : u ∈ gaussianSet θ b := ⟨hu, he.le⟩
  have hpos (z : ι → ℝ) (hz : ∀ i, 0 < z i) : 0 < dualSq s z :=
    Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hs i)) (hz i)) Finset.univ_nonempty
  obtain ⟨hf, heq, _⟩ := optimal_scales_of_support hK hu (fun i => (hs i).le)
    (Real.sqrt_pos.mpr (hpos u hu)) (Real.sq_sqrt (hpos u hu).le) (kkt_support hθ hα he)
  have hm : IsMinOn (dualSq s) (gaussianSet θ b) u := by
    apply isMinOn_iff.mpr
    intro w hw
    have hle := weak_duality hw.1 (Real.sqrt_pos.mpr (hpos w hw.1)) (Real.sq_sqrt (hpos w hw.1).le) (hf.2 w hw)
    rw [heq] at hle
    have hsquares := (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr hle
    simpa only [Real.sq_sqrt (hpos u hu).le, Real.sq_sqrt (hpos w hw.1).le] using hsquares
  refine ⟨α, ⟨hα, he, hK, hm, ?_⟩, fun β hβ => hauniq β ⟨hβ.1, hβ.2.1⟩⟩
  intro w hw hmw
  exact unique_dual_minimizer hs (gaussianSet_convex hθ) (fun _ hz => hz.1) hw hK hmw hm


/-- The zero-budget Gaussian energy set consists of the typical energy alone. -/
theorem gaussian_zero_budget {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    gaussianSet θ 0 = {θ} := by
  ext z
  constructor
  · intro hz
    let d := fun i => z i - θ i - θ i * Real.log (z i / θ i)
    have hn i : 0 ≤ d i := by
      have h := gaussian_tangent (hθ i) (hθ i) (hz.1 i)
      simpa [d, (hθ i).ne'] using h
    have hsum : (∑ i, d i)/2 ≤ 0 := hz.2
    have hzsum : ∑ i, d i = 0 := by
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)]
    apply funext
    intro i
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hzsum i (Finset.mem_univ i)
    by_contra hne
    have hrat : z i / θ i ≠ 1 := fun hr => hne ((div_eq_one_iff_eq (hθ i).ne').mp hr)
    have h := Real.log_lt_sub_one_of_pos (div_pos (hz.1 i) (hθ i)) hrat
    have heq : θ i * (z i / θ i) = z i := by field_simp [(hθ i).ne']
    dsimp [d] at he
    nlinarith [mul_lt_mul_of_pos_left h (hθ i)]
  · rintro rfl
    refine ⟨hθ, ?_⟩
    simp [gaussianRate, fun i => (hθ i).ne']

end MuonOutlier.BlockDual

