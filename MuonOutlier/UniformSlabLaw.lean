import MuonOutlier.UniformSlabRotation
import MuonOutlier.UniformSlabGradient

/-! Quantitative Gaussian slab probability in terms of the top covariance
eigenvalue, keeping the dimension dependence of the uniform bound. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory ProbabilityTheory Set Real Filter QuadraticSmallBall
open scoped ENNReal
noncomputable section

theorem uniform_slab {m : ℕ} (a : Fin (m+1) → ℝ) (hne : ∃ i, a i ≠ 0) (ht : ∑ i, a i = 0)
    {L : ℝ} (hL : 1 ≤ L) (hb : ∀ i, -1 ≤ a i ∧ a i ≤ L-1) :
    1/(60*(1+(π/2)/area*sqrt (L*((m+1:ℕ)+2)))) ≤
      (white (Fin (m+1))).real {g | halfQuad a g ∈ Ioo 0 1} := by
  let n := m+1
  let μ := white (Fin n)
  let S := {g : Fin n → ℝ | halfQuad a g ∈ Ioo 0 1}
  let v := sqrt (L*((n:ℝ)+2))
  let e := fun g : Fin n → ℝ => sqrt (∑ i, (a i * g i)^2)
  have hs : MeasurableSet S := (show Measurable (halfQuad a) by unfold halfQuad; fun_prop) measurableSet_Ioo
  have hi : Integrable e μ := grad_norm_int a
  have ha : 0 < area := by linarith [area_lower]
  have hc : (∫ p, speed a p ∂μ.prod μ) ≤ (∫ g in S, e g ∂μ) / area := by
    rw [integral_prod _ (speed_int a), ← integral_indicator hs, ← integral_div]
    apply integral_mono (speed_int a).integral_prod_left ((hi.indicator hs).div_const _)
    intro g
    change (∫ h, (kernel (halfQuad a g)/area)*|mixedQuad a (g,h)| ∂μ) ≤ S.indicator e g / area
    rw [integral_const_mul]
    by_cases h : g ∈ S
    · rw [indicator_of_mem h]
      have hq : (∫ h, |mixedQuad a (g,h)| ∂μ) ≤ e g := gaussian_abs_linear (fun i => a i*g i)
      calc
        _ ≤ (kernel (halfQuad a g)/area)*e g := by gcongr; exact div_nonneg (kernel_nonneg _) ha.le
        _ ≤ (1/area)*e g := by gcongr; exact kernel_le _
        _ = _ := by ring
    · simp [indicator_of_notMem h,kernel_out (show halfQuad a g ∉ Ioo 0 1 from h)]
  have hv := mean_grad_slab a hL hb
  change (∫ g in S, e g ∂μ) ≤ v * μ.real S at hv
  have h := sign_to_speed a hne ht
  change 1/60 - μ.real S ≤ π/2 * (∫ p, speed a p ∂μ.prod μ) at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (hc.trans (div_le_div_of_nonneg_right hv ha.le))
    (by positivity : 0 ≤ π/2))
  change 1/(60*(1+(π/2)/area*v)) ≤ μ.real S
  have hv0 : 0 ≤ v := sqrt_nonneg _
  apply (div_le_iff₀ (by positivity)).mpr
  linear_combination 60*hh

end
end MuonOutlier.UniformSlab
