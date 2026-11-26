import MuonOutlier.UniformSlabRadial
import MuonOutlier.UniformSlabSpeed

/-! The expected gradient norm on a positive quadratic slab. The radial
estimate applies after conditioning on direction and uses the actual
standard Gaussian product law. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory ProbabilityTheory Set Real Filter
open QuadraticSmallBall
open scoped ENNReal
noncomputable section

theorem coordinate_second_int {n : ℕ} (i : Fin n) :
    Integrable (fun g : Fin n → ℝ => (g i)^2) (white (Fin n)) := by
  exact (RadialMoments.squareGaussian_memLp.comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)).integrable one_le_two

theorem grad_norm_int {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun g : Fin n → ℝ => sqrt (∑ i, (a i*g i)^2)) (white (Fin n)) := by
  let e := fun g : Fin n → ℝ => ∑ i, (a i*g i)^2
  have he (g) : 0 ≤ e g := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : Integrable e (white (Fin n)) := by
    unfold e
    simp_rw [mul_pow]
    exact integrable_finsetSum _ fun i _ => (coordinate_second_int i).const_mul _
  have hme : Continuous e := by unfold e; fun_prop
  apply ((integrable_const (μ:=white (Fin n)) (1:ℝ)).add hsq).mono'
    (Real.continuous_sqrt.comp hme).aestronglyMeasurable (ae_of_all _ ?_)
  intro g
  change ‖sqrt (e g)‖ ≤ 1+e g
  rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt (he g),sq_nonneg (sqrt (e g)-1)]

theorem mean_grad_slab {m : ℕ} (a : Fin (m+1) → ℝ) {L : ℝ}
    (hL : 1 ≤ L) (hb : ∀ i, -1 ≤ a i ∧ a i ≤ L-1) :
    let S := {g : Fin (m+1) → ℝ | halfQuad a g ∈ Ioo 0 1}
    (∫ g in S, sqrt (∑ i, (a i*g i)^2) ∂white (Fin (m+1))) ≤
      sqrt (L*((m+1:ℕ)+2)) * (white (Fin (m+1))).real S := by
  let n := m+1
  let μ := white (Fin n)
  let S := {g : Fin n → ℝ | halfQuad a g ∈ Ioo 0 1}
  let e := fun g : Fin n → ℝ => ∑ i, (a i*g i)^2
  let v := sqrt (L*((n:ℝ)+2))
  have hmu : IsProbabilityMeasure μ := inferInstance
  have hs : MeasurableSet S := (show Measurable (halfQuad a) by unfold halfQuad; fun_prop) measurableSet_Ioo
  have he (g) : 0 ≤ e g := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hr : Integrable (@radiusSum n) μ := integrable_finsetSum _ fun i _ => coordinate_second_int i
  have hroot : Integrable (fun g => sqrt (e g)) μ := grad_norm_int a
  have hN : 0 < L*((n:ℝ)+2) := mul_pos (by linarith) (by positivity)
  have hv : 0 < v := sqrt_pos.mpr hN
  have hve : v^2 = L*((n:ℝ)+2) := Real.sq_sqrt hN.le
  have hcmp : (∫ g in S, (2*v)*sqrt (e g) ∂μ) ≤ ∫ g in S, L*(radiusSum g+2)+v^2 ∂μ := by
    apply setIntegral_mono_on (hroot.const_mul _).integrableOn
      (((hr.add (integrable_const _)).const_mul L).add (integrable_const _)).integrableOn hs
    intro g hg
    change 2*v*sqrt (e g) ≤ L*(radiusSum g+2)+v^2
    have hh := grad_energy a g hL hb hg
    change e g ≤ L*(radiusSum g+2) at hh
    nlinarith [sq_nonneg (v-sqrt (e g)), Real.sq_sqrt (he g)]
  have hrad := slab_second a
  change (∫ g in S, radiusSum g ∂μ) ≤ n * μ.real S at hrad
  have hri : Integrable (fun g : Fin n → ℝ => L*(radiusSum g + 2)) μ :=
    (hr.add (integrable_const _)).const_mul _
  rw [integral_const_mul,integral_add hri.integrableOn
    (integrable_const _),integral_const_mul,integral_add (f:=radiusSum) (g:=fun _ => (2:ℝ)) hr.integrableOn (integrable_const _),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hcmp
  change (∫ g in S, sqrt (e g) ∂μ) ≤ v * μ.real S
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*v)).mp
  calc
    _ ≤ _ := hcmp
    _ ≤ L*((n:ℝ)*μ.real S + μ.real S*2)+μ.real S*v^2 := by gcongr
    _ = 2*v*(v*μ.real S) := by linear_combination -μ.real S*hve

end
end MuonOutlier.UniformSlab
