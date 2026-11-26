import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Characteristic function estimates for well-spread quadratic forms in C.2. -/
namespace MuonOutlier.QuadraticInterval
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal

/-- Fourth power of the absolute one-dimensional quadratic characteristic
function, evaluated directly by the complex Gaussian integral. -/
theorem square_char_fourth (v : ℝ) :
    ‖∫ x : ℝ, Complex.exp ((v:ℂ)*x^2*Complex.I) ∂gaussianReal 0 1‖^4 *
      (1+4*v^2) = 1 := by
  let q := (1/2 : ℂ)-(v:ℂ)*Complex.I
  have hq : 0 < q.re := by simp [q]
  let k := sqrt (2*π)
  have hk : 0 < k := sqrt_pos_of_pos (by positivity)
  have heval : (∫ x : ℝ, Complex.exp ((v:ℂ)*x^2*Complex.I) ∂gaussianReal 0 1) =
      (k:ℂ)⁻¹ * ((π:ℂ)/q)^(1/2:ℂ) := by
    rw [← integral_gaussian_complex hq,← integral_const_mul]
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [Complex.real_smul,gaussianPDFReal]
    simp only [NNReal.coe_one,mul_one,sub_zero,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_exp,
      Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat,mul_assoc,← Complex.exp_add]
    congr 2
    dsimp [q]
    ring
  have hcp := Complex.cpow_nat_inv_pow ((π:ℂ)/q) (n:=2) (by norm_num)
  norm_num only [Nat.cast_ofNat,← one_div] at hcp
  have hcp' := congrArg norm hcp
  rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hcp'
  have hqnorm : ‖q‖^2 = (1+4*v^2)/4 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; dsimp [q]; simp; ring
  have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => by simp [h] at hq)
  have hk2 : k^2 = 2*π := Real.sq_sqrt (by positivity)
  rw [heval,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,mul_pow]
  have hx : ‖((π:ℂ)/q)^(1/2:ℂ)‖^4 = (π/‖q‖)^2 := by rw [← hcp']; ring
  rw [hx, inv_pow]
  field_simp [hk.ne', hq0]
  nlinarith [show k^4 = (2*π)^2 by rw [←hk2];ring,
    show 4*‖q‖^2 = 1+4*v^2 by linarith]

/-- Log concavity bounds the product of characteristic-function
denominators without selecting a partition of the coordinates. -/
theorem spread_product {ι : Type*} [Fintype ι] {a : ι → ℝ} {V : ℝ}
    (hV : 0 < V) (hs : ∑ i, a i^2 = V^2) (ha : ∀ i, |a i| ≤ V/2) (t : ℝ) :
    (1+(V*t)^2)^4 ≤ ∏ i, (1+4*(a i*t)^2) := by
  let w := fun i => 4*a i^2/V^2
  have hw i : 0 ≤ w i := by dsimp [w]; positivity
  have hw1 i : w i ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hV)).mpr
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ V/2)).mpr (ha i)
    rw [sq_abs] at hsq; nlinarith
  have hsum : ∑ i, w i = 4 := by unfold w; rw [← Finset.sum_div,← Finset.mul_sum,hs]; field_simp
  let A := 1+(V*t)^2
  have hp : 0 < A := by dsimp [A]; positivity
  have hterm i : w i*log A ≤ log (1+4*(a i*t)^2) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show A ∈ Ioi (0:ℝ) from hp)
      (show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ)<1)) (hw i) (sub_nonneg.mpr (hw1 i)) (by ring)
    change w i*log A+(1-w i)*log 1 ≤ log (w i*A+(1-w i)*1) at h
    have he : w i*A+(1-w i)*1 = 1+4*(a i*t)^2 := by dsimp [w,A];field_simp [hV.ne'];ring
    rw [he] at h
    simpa using h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [← Finset.sum_mul,hsum,← Real.log_prod (fun i _ => (by positivity : (1+4*(a i*t)^2:ℝ) ≠ 0))] at h
  apply (Real.log_le_log_iff (pow_pos hp _) (Finset.prod_pos (fun i _ => by positivity))).mp
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

noncomputable def normals (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => gaussianReal 0 1)
def raw {ι : Type*} [Fintype ι] (a x : ι → ℝ) := ∑ i, a i*(x i)^2

theorem raw_measurable {ι : Type*} [Fintype ι] (a : ι → ℝ) : Measurable (raw a) := by unfold raw; fun_prop

/-- The actual law under independent standard normal coordinates has the
Cauchy-shaped characteristic-function bound for all real frequencies. -/
theorem spread_char {ι : Type*} [Fintype ι] {a : ι → ℝ} {V : ℝ}
    (hV : 0 < V) (hs : ∑ i, a i^2 = V^2) (ha : ∀ i, |a i| ≤ V/2) (t : ℝ) :
    ‖charFun ((normals ι).map (raw a)) t‖ ≤ (1+(V*t)^2)⁻¹ := by
  let μ := normals ι
  let X := fun i (g : ι → ℝ) => a i*(g i)^2
  let f := fun i => charFun (μ.map (X i)) t
  have hm i : Measurable (X i) := by dsimp [X]; fun_prop
  have hd : iIndepFun X μ := iIndepFun_pi (X := fun i (z : ℝ) => a i*z^2) (fun i => by fun_prop)
  have hphi : charFun (μ.map (raw a)) t = ∏ i, f i := by
    have hh := congrFun (hd.charFun_map_fun_sum_eq_prod (fun i => (hm i).aemeasurable)) t
    change charFun (μ.map (fun g => ∑ i, X i g)) t = ∏ i, charFun (μ.map (X i)) t
    simpa only [Finset.prod_apply] using hh
  have hterm i : ‖f i‖^4 * (1+4*(a i*t)^2) = 1 := by
    have hid : f i = ∫ x : ℝ, Complex.exp (((a i*t:ℝ):ℂ)*x^2*Complex.I) ∂gaussianReal 0 1 := by
      unfold f; rw [charFun_apply_real, integral_map (hm i).aemeasurable (by fun_prop)]
      have hh := integral_comp_eval (X := fun _ : ι => ℝ) (μ := fun _ => gaussianReal 0 1)
        (i := i) (f := fun x : ℝ => Complex.exp (((a i*t:ℝ):ℂ)*x^2*Complex.I)) (by fun_prop)
      rw [← hh]
      apply integral_congr_ae; filter_upwards [] with x
      unfold X; push_cast; congr 1; ring
    rw [hid]; exact square_char_fourth _
  have he := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hterm i)
  rw [Finset.prod_mul_distrib,Finset.prod_const_one,Finset.prod_pow] at he
  have hbound := mul_le_mul_of_nonneg_left (spread_product hV hs ha t)
    (show 0 ≤ (∏ i, ‖f i‖)^4 by positivity)
  change ‖charFun (μ.map (raw a)) t‖ ≤ _
  rw [hphi,norm_prod]
  rw [← one_div]; apply (le_div_iff₀ (by positivity : 0 < 1+(V*t)^2)).mpr
  have hh : ((∏ i, ‖f i‖)*(1+(V*t)^2))^4 ≤ 1^4 := by rw [mul_pow,one_pow]; exact hbound.trans_eq he
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num : (0:ℝ) ≤ 1) hh

/-- A standard-normal smoothing frequency converts characteristic decay
into a unit-interval mass bound. Both iterated integrals are probability
integrals of a bounded kernel, so Fubini applies without density assumptions. -/
theorem interval_of_char (μ : Measure ℝ) [IsProbabilityMeasure μ] {V : ℝ} (hV : 0 < V)
    (hφ : ∀ t, ‖charFun μ t‖ ≤ (1+(V*t)^2)⁻¹) (x : ℝ) :
    μ.real (Icc x (x+1)) ≤ 8/V := by
  let c := x+1/2
  let γ := gaussianReal 0 1
  let K := fun (y t : ℝ) => Complex.exp ((t:ℂ)*(y-c)*Complex.I)
  let w := fun y : ℝ => exp (-(y-c)^2/2)
  have hkn (t y : ℝ) : ‖K y t‖ = 1 := by
    change ‖Complex.exp ((t:ℂ)*(y-c)*Complex.I)‖ = _
    rw [Complex.norm_exp]; simp
  have hkw (y : ℝ) : (∫ t, K y t ∂γ) = (w y:ℂ) := by
    have h := charFun_gaussianReal (μ := 0) (v := 1) (y-c)
    rw [charFun_apply_real] at h
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,NNReal.coe_one,Complex.ofReal_one,one_mul,
      zero_sub,Complex.ofReal_sub] at h
    convert h using 1
    · apply integral_congr_ae; filter_upwards [] with t
      unfold K; congr 1; ring
    · unfold w; push_cast; ring_nf
  have hint : Integrable (Function.uncurry K) (μ.prod γ) := by
    apply (integrable_const (1:ℝ)).mono' (by dsimp [K,Function.uncurry]; fun_prop)
    exact Eventually.of_forall (fun p => (hkn p.2 p.1).le)
  have hchar (t : ℝ) : ‖∫ y, K y t ∂μ‖ ≤ (1+(V*t)^2)⁻¹ := by
    have he : (∫ y, K y t ∂μ) = Complex.exp (-(t:ℂ)*c*Complex.I)*charFun μ t := by
      rw [charFun_apply_real,← integral_const_mul]
      apply integral_congr_ae; filter_upwards [] with y
      rw [← Complex.exp_add]; unfold K; congr 1; ring
    rw [he,norm_mul,Complex.norm_exp]; simpa using hφ t
  let bnd := fun t : ℝ => (1+(V*t)^2)⁻¹
  have hbnd (t : ℝ) : 0 ≤ bnd t := by dsimp [bnd]; positivity
  have hi : Integrable bnd γ := by
    apply (integrable_const (1:ℝ)).mono' (by dsimp [bnd]; fun_prop)
    filter_upwards [] with t
    rw [Real.norm_eq_abs,abs_of_nonneg (hbnd t)]
    change (1+(V*t)^2)⁻¹ ≤ 1
    rw [← one_div]; exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (V*t)])
  have hpdf (t : ℝ) : gaussianPDFReal 0 1 t ≤ 1 := by
    unfold gaussianPDFReal; simp only [NNReal.coe_one,mul_one,sub_zero]
    have h1 : 1 ≤ sqrt (2*π) := by
      have h := sqrt_le_sqrt (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*π); simpa using h
    have h2 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t] : -t^2/2 ≤ 0)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by simpa using (inv_le_one_of_one_le₀ h1))
  have hpdfint : (∫ t, bnd t ∂γ) ≤ π/V := by
    change (∫ t, bnd t ∂gaussianReal 0 1) ≤ _
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
    apply le_trans (integral_mono_of_nonneg (Eventually.of_forall (fun t => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hbnd t)))
      (integrable_inv_one_add_mul_sq hV.ne') (Eventually.of_forall (fun t => (by
        simpa only [smul_eq_mul,one_mul] using mul_le_mul_of_nonneg_right (hpdf t) (hbnd t))))) _
    simp only [integral_univ_inv_one_add_mul_sq,abs_of_pos hV,le_refl]
  have wbound : (∫ y, w y ∂μ) ≤ π/V := by
    have HH := integral_integral_swap hint
    have he : ((∫ y, w y ∂μ : ℝ):ℂ) = ∫ t, (∫ y, K y t ∂μ) ∂γ := by
      rw [← HH]
      simp only [hkw,integral_complex_ofReal]
    have ht := norm_integral_le_integral_norm (μ := γ) (fun t => ∫ y, K y t ∂μ)
    rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun y => (Real.exp_pos _).le))] at ht
    exact ht.trans ((integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) hi
      (Eventually.of_forall hchar)).trans hpdfint)
  have hsmall (y : ℝ) (hy : y ∈ Icc x (x+1)) : (1:ℝ)/2 ≤ w y := by
    obtain ⟨hyl,hyu⟩ := hy
    have h1 : (y-c)^2 ≤ 1 := by dsimp [c]; nlinarith [mul_nonneg (sub_nonneg.mpr hyl) (sub_nonneg.mpr hyu)]
    have hh := Real.add_one_le_exp (-(y-c)^2/2)
    dsimp [w]; linarith
  have hiw : Integrable w μ := by
    apply (integrable_const (1:ℝ)).mono' (by dsimp [w]; fun_prop)
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y-c)])
  have hpt : (Icc x (x+1)).indicator (fun _ => (1:ℝ)/2) ≤ w := by
    intro y; by_cases hy : y ∈ Icc x (x+1)
    · rw [indicator_of_mem hy]; exact hsmall y hy
    · rw [indicator_of_notMem hy]; exact (exp_pos _).le
  have h := integral_mono ((integrable_const _).indicator measurableSet_Icc) hiw hpt
  rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul] at h
  apply (le_div_iff₀ hV).mpr
  have h' := (le_div_iff₀ hV).mp (h.trans wbound)
  nlinarith [Real.pi_lt_four]

/-- In the spread case every translated unit interval obeys the bound. -/
theorem spread_interval {ι : Type*} [Fintype ι] {a : ι → ℝ} {V : ℝ}
    (hV : 0 < V) (hs : ∑ i, a i^2 = V^2) (ha : ∀ i, |a i| ≤ V/2) (x : ℝ) :
    (normals ι).real {g | raw a g ∈ Icc x (x+1)} ≤ 8/V := by
  let _ : IsProbabilityMeasure (normals ι) := by unfold normals; infer_instance
  let _ := (Measure.isProbabilityMeasure_map_iff (raw_measurable a).aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure (normals ι))
  have h := interval_of_char ((normals ι).map (raw a)) hV (spread_char hV hs ha) x
  change (normals ι).real (raw a ⁻¹' Icc x (x+1)) ≤ _
  simpa only [Measure.real, Measure.map_apply (raw_measurable a) measurableSet_Icc] using h

end MuonOutlier.QuadraticInterval
