import MuonOutlier.QuadraticIntervalFourier
import Mathlib.MeasureTheory.Integral.Pi

/-! Eventwise changes of Gaussian variance for the dominant coefficient
argument of Lemma C.2. -/
namespace MuonOutlier.QuadraticInterval
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal Topology
variable {ι : Type*} [Fintype ι]

/-- Lebesgue density of independent positive-variance normal coordinates. -/
theorem diagonal_density (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal 0 (v i)) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi]
  let μ := fun i => (volume : Measure ℝ).restrict (s i)
  have hi : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 (v i) (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 (v i)).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => Finset.prod_nonneg
    (fun i _ => gaussianPDFReal_nonneg 0 (v i) (x i)))),integral_fintype_prod_eq_prod]
  simp_rw [fun i => gaussianReal_apply_eq_integral 0 (hv i)]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 (v i)))

/-- A scaled normal coordinate has variance equal to the square of its scale. -/
theorem diagonal_map (k : ι → ℝ) :
    (normals ι).map (fun x i => k i*x i) =
      Measure.pi (fun i => gaussianReal 0 (NNReal.mk ((k i)^2) (sq_nonneg _))) := by
  let _ (i : ι) : IsProbabilityMeasure ((gaussianReal 0 1).map (k i * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  rw [normals,Measure.pi_map_pi (f := fun i (x : ℝ) => k i*x) (fun i => (measurable_const_mul _).aemeasurable)]
  simp_rw [gaussianReal_map_const_mul,mul_zero,mul_one]

/-- The log likelihood of the standard normal relative to its scaled
version is explicit, including its normalizing constant. -/
theorem scalar_density_ratio {k : ℝ} (hk : 0 < k) (x : ℝ) :
    gaussianPDFReal 0 1 x = exp (log k+ (1/k^2-1)*x^2/2) *
      gaussianPDFReal 0 (NNReal.mk (k^2) (sq_nonneg _)) x := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero,NNReal.coe_mk]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*π),Real.sqrt_sq hk.le,Real.exp_add,Real.exp_log hk]
  have HE : (1/k^2-1)*x^2/2 + -(x^2)/(2*k^2) = -(x^2)/2 := by field_simp [hk.ne']; ring
  rw [mul_assoc k,show exp ((1/k^2-1)*x^2/2) * ((sqrt (2*π)*k)⁻¹ * exp (-(x^2)/(2*k^2))) =
    (sqrt (2*π)*k)⁻¹ * exp (-(x^2)/2) by rw [mul_left_comm,← Real.exp_add,HE]]
  field_simp [hk.ne']

/-- Bound a probability after a coordinate change using the likelihood
only on the specified measurable event. -/
theorem compare_variances (k : ι → ℝ) (hk : ∀ i, 0 < k i) {E : Set (ι → ℝ)} (hE : MeasurableSet E)
    {C : ℝ} (hC : ∀ x ∈ E, ∑ i, (log (k i)+(1/(k i)^2-1)*(x i)^2/2) ≤ C) :
    (normals ι).real E ≤ exp C*(normals ι).real {x | (fun i => k i*x i) ∈ E} := by
  let v := fun i => (NNReal.mk ((k i)^2) (sq_nonneg _))
  have hv i : v i ≠ 0 := by apply NNReal.coe_ne_zero.mp; exact pow_ne_zero _ (hk i).ne'
  have hM : Measurable (fun (x : ι → ℝ) i => k i*x i) := by fun_prop
  have hnorm : (normals ι) E = ∫⁻ x in E, ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
    rw [normals,diagonal_density (fun _ => 1) (fun _ => one_ne_zero),withDensity_apply _ hE]
  have hscaled : (normals ι) {x | (fun i => k i*x i) ∈ E} =
      ∫⁻ x in E, ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (x i)) := by
    change (normals ι) ((fun (x : ι → ℝ) i => k i*x i) ⁻¹' E) = _
    rw [← Measure.map_apply hM hE,diagonal_map,diagonal_density v hv,withDensity_apply _ hE]
  have hbound : (normals ι) E ≤ ENNReal.ofReal (exp C)*(normals ι) {x | (fun i => k i*x i) ∈ E} := by
    rw [hnorm,hscaled,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hE
    intro x hx
    rw [← ENNReal.ofReal_mul (exp_pos C).le]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [fun i => scalar_density_ratio (hk i) (x i)]
    rw [Finset.prod_mul_distrib,← Real.exp_sum]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hC x hx)) (Finset.prod_nonneg (fun _ _ =>
      gaussianPDFReal_nonneg _ _ _))
  let _ : IsProbabilityMeasure (normals ι) := by unfold normals;infer_instance
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hbound
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,Measure.real] using hR

/-- The elementary log likelihood estimate for the residual exponential tilt. -/
theorem log_remainder {u : ℝ} (hu : |u| ≤ 1/4) :
    -log (1-u)-u ≤ 2*u^2 := by
  have hub := abs_le.mp hu
  have hp : 0 < 1-u := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  apply le_trans (sub_le_sub_right hl u)
  have he : (1-u)⁻¹-1-u = u^2/(1-u) := by field_simp [hp.ne']; ring
  rw [he,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hub.2 (sq_nonneg u)]

/-- When the residual centered sum is large, the normalizing factor of
the tilt costs at most e, uniformly in the number of coordinates. -/
theorem residual_likelihood {a : ι → ℝ} {r t : ℝ} (hr : 0 < r) (ht : t = 1/(8*r))
    (hs : ∑ i, a i^2 = r^2) (x : ι → ℝ) :
    let k := fun i => (sqrt (1-2*t*a i))⁻¹
    (∀ i, 0 < k i) ∧
    ∑ i, (log (k i)+(1/(k i)^2-1)*(x i)^2/2) ≤ 1-t*(∑ i, a i*((x i)^2-1)) := by
  let k := fun i => (sqrt (1-2*t*a i))⁻¹
  have hav i : |a i| ≤ r := by
    have hh := Finset.single_le_sum (s := Finset.univ) (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
    rw [hs,← sq_abs] at hh
    exact (sq_le_sq₀ (abs_nonneg _) hr.le).mp hh
  have hu i : |2*t*a i| ≤ 1/4 := by
    rw [abs_mul,abs_of_pos (show 0<2*t by rw [ht];positivity)]
    calc
      _ ≤ 2*t*r := mul_le_mul_of_nonneg_left (hav i) (by rw [ht];positivity)
      _ = _ := by rw [ht]; field_simp [hr.ne']; norm_num
  have hp i : 0 < 1-2*t*a i := by linarith [(abs_le.mp (hu i)).2]
  have hsqr i : 1/(k i)^2 = 1-2*t*a i := by
    dsimp only [k];rw [inv_pow,one_div,inv_inv,Real.sq_sqrt (hp i).le]
  have hlog i : log (k i) = -log (1-2*t*a i)/2 := by
    dsimp only [k];rw [Real.log_inv,Real.log_sqrt (hp i).le];ring
  refine ⟨fun i => inv_pos.mpr (sqrt_pos_of_pos (hp i)),?_⟩
  have hterm i : log (k i)+(1/(k i)^2-1)*(x i)^2/2 ≤ (2*t)^2*(a i)^2-t*(a i*((x i)^2-1)) := by
    rw [hsqr,hlog];nlinarith [log_remainder (hu i)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hs] at hh
  have he : (2*t)^2*r^2 ≤ 1 := by rw [ht]; field_simp [hr.ne'];nlinarith [sq_nonneg r]
  exact hh.trans (sub_le_sub_right he _)

end MuonOutlier.QuadraticInterval
