import MuonOutlier.MatchedMatrixInputs
import MuonOutlier.QuadraticSmallBallRotation

/-! A positive quadratic slab truncates the radius from above at each
fixed angle. The conditional second radial moment therefore decreases. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory ProbabilityTheory Set Real WithLp GaussianDirection MatchedMatrix
open QuadraticSmallBall SphereGain
open scoped ENNReal
noncomputable section

theorem truncated_second (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun r : ℝ => r^2) ρ) (hmean : (∫ r, r^2 ∂ρ) = 1)
    (hn : ∀ᵐ r ∂ρ, r ≠ 0) (a : ℝ) :
    (∫ r in {r : ℝ | r^2*a ∈ Ioo 0 1}, r^2 ∂ρ) ≤ ρ.real {r : ℝ | r^2*a ∈ Ioo 0 1} := by
  let S := {r : ℝ | r^2*a ∈ Ioo 0 1}
  have hm : MeasurableSet S := (show Measurable (fun r : ℝ => r^2*a) by fun_prop) measurableSet_Ioo
  change (∫ r in S, r^2 ∂ρ) ≤ ρ.real S
  have hone (s : Set ℝ) : (∫ _ in s, (1:ℝ) ∂ρ) = ρ.real s := by simp
  rw [← hone]
  by_cases ha : 0 < a
  · by_cases h : 1 ≤ a
    · apply setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn hm
      intro r hr
      have hb : r^2*a < 1 := hr.2
      nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h)]
    · have hc : (∫ _ in Sᶜ, (1:ℝ) ∂ρ) ≤ ∫ r in Sᶜ, r^2 ∂ρ := by
        apply integral_mono_ae (integrable_const _) hint.integrableOn
        filter_upwards [ae_restrict_mem hm.compl, ae_restrict_of_ae hn] with r hr hrn
        have hs : 0 < r^2*a := mul_pos (sq_pos_of_ne_zero hrn) ha
        have hh : 1 ≤ r^2*a := le_of_not_gt (fun lt => hr ⟨hs,lt⟩)
        nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (le_of_not_ge h))]
      have h0 := integral_add_compl hm (integrable_const (μ:=ρ) (1:ℝ))
      have h1 := integral_add_compl hm hint
      rw [hmean] at h1
      rw [show (∫ _ : ℝ, (1:ℝ) ∂ρ) = 1 by simp] at h0
      linarith
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr =>
      (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_gt ha))) hr.1
    simp [he]

def radiusSum {n : ℕ} (g : Fin n → ℝ) : ℝ := ∑ i, (g i)^2

theorem of_scaled_dir {n : ℕ} (z : Direction n) (r : ℝ) :
    radiusSum (fun i => sqrt n * r * coord i z) = (n:ℝ)*r^2 := by
  simp only [radiusSum, mul_pow, ← Finset.mul_sum, coord_sq_sum, mul_one, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem quad_of_scaled_dir {n : ℕ} (a : Fin n → ℝ) (z : Direction n) (r : ℝ) :
    halfQuad a (fun i => sqrt n * r * coord i z) = r^2*((n:ℝ)*halfQuad a (fun i => coord i z)) := by
  simp only [halfQuad, Finset.mul_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem raw_gaussian_from_shell (m : ℕ) :
    (gaussianCoupling (m+1)).map (fun p : ShellMatrix.Pair (m+1) =>
      fun i => sqrt (m+1 : ℕ) * p.1 * coord i p.2) = white (Fin (m+1)) := by
  let n := m+1
  let h := gaussian_coupling_law m
  let f := fun x : Space m => fun i : Fin n => sqrt n * x i
  have hm : Measurable f := by unfold f; fun_prop
  have hval := congrArg (Measure.map f) h
  change ((gaussianCoupling n).map (fun p : ShellMatrix.Pair n => p.1 • p.2.val)).map f =
    ((stdGaussian (Space m)).map (fun g => (sqrt (n:ℝ))⁻¹ • g)).map f at hval
  rw [Measure.map_map hm (by fun_prop),Measure.map_map hm (by fun_prop)] at hval
  have hp : 0 < (n:ℝ) := by dsimp [n]; positivity
  have he : f ∘ (fun g : Space m => (sqrt (n:ℝ))⁻¹ • g) = (fun g : Space m => g.ofLp) := by
    funext g i
    change sqrt (n:ℝ) * ((sqrt (n:ℝ))⁻¹ * g i) = g i
    rw [← mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr hp).ne', one_mul]
  rw [he, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)] at hval
  have hid : (fun g : Space m => g.ofLp) ∘ toLp 2 = (id : (Fin n → ℝ) → _) := rfl
  rw [hid,Measure.map_id] at hval
  convert! hval using 2
  ext p i
  change sqrt (n:ℝ)*p.1*coord i p.2 = sqrt (n:ℝ)*(p.1*coord i p.2)
  ring

theorem slab_second {m : ℕ} (a : Fin (m+1) → ℝ) :
    let S := {g : Fin (m+1) → ℝ | halfQuad a g ∈ Ioo 0 1}
    (∫ g in S, radiusSum g ∂white (Fin (m+1))) ≤ (m+1:ℕ) * (white (Fin (m+1))).real S := by
  let n := m+1
  let ρ := gaussianRadialLaw n
  let σ := uniformSphere n
  have hn : 0 < n := Nat.succ_pos _
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (show Measurable (@normalRadius n) by unfold normalRadius; fun_prop).aemeasurable).mpr inferInstance
  have hr := radial_second n hn
  have hi : Integrable (fun r : ℝ => r^2) ρ := by
    by_contra h
    rw [integral_undef h] at hr
    norm_num at hr
  have h0 : ∀ᵐ r ∂ρ, r ≠ 0 := by
    apply ae_iff.mpr
    simpa [ρ,n,gaussianRadialLaw] using gaussian_radius_atomless m 0
  let f := fun p : ShellMatrix.Pair n => fun i => sqrt n * p.1 * coord i p.2
  have hf : Measurable f := by unfold f; fun_prop
  let S := {g : Fin n → ℝ | halfQuad a g ∈ Ioo 0 1}
  have hs : MeasurableSet S := (show Measurable (halfQuad a) by unfold halfQuad; fun_prop) measurableSet_Ioo
  let A := f ⁻¹' S
  have hm := hf hs
  let μ := ρ.prod σ
  have hpush : μ.map f = white (Fin n) := raw_gaussian_from_shell m
  have hradius : ∀ p : ShellMatrix.Pair n, radiusSum (f p) = n*p.1^2 := fun p => of_scaled_dir p.2 p.1
  have hi2 : Integrable (fun p : ShellMatrix.Pair n => (n:ℝ)*p.1^2) μ := (hi.const_mul (n:ℝ)).comp_fst σ
  have hweight := hi2.indicator hm
  have hunit := (integrable_const (μ:=μ) (n:ℝ)).indicator hm
  have hid (r : ℝ) (z : Direction n) :
      (r,z) ∈ A ↔ r^2*((n:ℝ)*halfQuad a (fun i => coord i z)) ∈ Ioo 0 1 := by
    change halfQuad a (f (r,z)) ∈ Ioo 0 1 ↔ _
    rw [show halfQuad a (f (r,z)) = _ from quad_of_scaled_dir a z r]
  have comp : (∫ p, A.indicator (fun p => (n:ℝ)*p.1^2) p ∂μ) ≤
      ∫ p, A.indicator (fun _ => (n:ℝ)) p ∂μ := by
    rw [integral_prod_symm _ hweight,integral_prod_symm _ hunit]
    apply integral_mono hweight.integral_prod_right hunit.integral_prod_right
    intro z
    let c := (n:ℝ)*halfQuad a (fun i => coord i z)
    let R := {r : ℝ | r^2*c ∈ Ioo 0 1}
    have hmR : MeasurableSet R := (show Measurable (fun r : ℝ => r^2*c) by fun_prop) measurableSet_Ioo
    have he (g : ℝ → ℝ) (r : ℝ) :
        A.indicator (fun p => g p.1) (r,z) = R.indicator g r := by
      by_cases h : r ∈ R
      · rw [indicator_of_mem ((hid r z).mpr h),indicator_of_mem h]
      · rw [indicator_of_notMem (fun hh => h ((hid r z).mp hh)),indicator_of_notMem h]
    change (∫ r, A.indicator (fun p => (n:ℝ)*p.1^2) (r,z) ∂ρ) ≤
      ∫ r, A.indicator (fun _ => (n:ℝ)) (r,z) ∂ρ
    simp_rw [he (fun r => (n:ℝ)*r^2),he (fun _ => (n:ℝ))]
    rw [integral_indicator hmR,integral_indicator hmR, integral_const_mul,setIntegral_const,smul_eq_mul,mul_comm (ρ.real R)]
    exact mul_le_mul_of_nonneg_left (truncated_second ρ hi hr h0 c) (Nat.cast_nonneg _)
  change (∫ g in S, radiusSum g ∂white (Fin n)) ≤ (n:ℝ)*(white (Fin n)).real S
  rw [← hpush, ← integral_indicator hs, integral_map hf.aemeasurable
    ((show Measurable (@radiusSum n) by unfold radiusSum; fun_prop).indicator hs).aestronglyMeasurable,
    measureReal_def, Measure.map_apply hf hs]
  have hsame (p : ShellMatrix.Pair n) :
      S.indicator radiusSum (f p) = A.indicator (fun v => (n:ℝ)*v.1^2) p := by
    by_cases h : f p ∈ S
    · rw [indicator_of_mem h,indicator_of_mem (show p ∈ A from h),hradius]
    · rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ A from h)]
  simp_rw [hsame]
  have hconst : (∫ p, A.indicator (fun _ => (n:ℝ)) p ∂μ) = n * μ.real A := by
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
  exact comp.trans_eq hconst

end
end MuonOutlier.UniformSlab
