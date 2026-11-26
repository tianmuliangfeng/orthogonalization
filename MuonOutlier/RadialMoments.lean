import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix H: the radial law with matched moments. The law is normalized
Lebesgue measure restricted to the closed interval. The radius itself is the
coordinate on this probability space. -/

namespace MuonOutlier.RadialMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

noncomputable def uniformShell (m d : ℝ) : Measure ℝ :=
  cond volume (Icc (m-d) (m+d))

theorem uniformShell_probability (m : ℝ) {d : ℝ} (hd : 0 < d) :
    IsProbabilityMeasure (uniformShell m d) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc, ENNReal.ofReal_ne_zero_iff]
    linarith
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- The coordinate lies in the stated interval almost surely. -/
theorem uniformShell_support (m d : ℝ) :
    ∀ᵐ x ∂uniformShell m d, x ∈ Icc (m-d) (m+d) := ae_cond_mem measurableSet_Icc

theorem uniformShell_singleton (m d z : ℝ) : uniformShell m d {z} = 0 :=
  (cond_absolutelyContinuous : uniformShell m d ≪ volume) (measure_singleton z)

theorem integral_uniformShell (m : ℝ) {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformShell m d) =
      (2*d)⁻¹ * ∫ x in m-d..m+d, f x := by
  have hab : m - d ≤ m + d := by linarith
  rw [uniformShell, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  ring

theorem uniform_mean (m : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ x, x ∂uniformShell m d) = m := by
  rw [integral_uniformShell m hd, integral_id]
  field_simp
  ring

theorem uniform_second (m : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ x, x^2 ∂uniformShell m d) = m^2 + d^2/3 := by
  rw [integral_uniformShell m hd, integral_pow]
  norm_num
  field_simp
  ring

theorem uniform_variance (m : ℝ) {d : ℝ} (hd : 0 < d) :
    variance (fun x : ℝ => x) (uniformShell m d) = d^2/3 := by
  rw [variance_eq_integral (X := fun x : ℝ => x) (μ := uniformShell m d) measurable_id.aemeasurable, uniform_mean m hd,
    integral_uniformShell m hd, intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2) m,
    integral_pow]
  norm_num
  field_simp
  ring

noncomputable def halfWidth (m : ℝ) : ℝ := Real.sqrt (3 * (1-m^2))

/-- The half-width in H.1 matches the first two raw moments (and the variance)
at every nondegenerate width. -/
theorem matched_uniform_moments {m : ℝ} (hm : m^2 < 1) :
    (∫ x, x ∂uniformShell m (halfWidth m)) = m ∧
    (∫ x, x^2 ∂uniformShell m (halfWidth m)) = 1 ∧
    variance (fun x : ℝ => x) (uniformShell m (halfWidth m)) = 1-m^2 := by
  have h : 0 < 3 * (1 - m ^ 2) := by linarith
  have hd : 0 < halfWidth m := Real.sqrt_pos.mpr h
  have hs : halfWidth m ^ 2 = 3 * (1 - m ^ 2) := Real.sq_sqrt h.le
  rw [uniform_mean m hd, uniform_second m hd, uniform_variance m hd, hs]
  exact ⟨rfl, by ring, by ring⟩

/-- Once the Gaussian radius mean approaches one, the chosen interval
collapses to radius one and its lower endpoint is eventually positive. -/
theorem endpoints_tendsto {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 1)) :
    Tendsto (fun n => m n - halfWidth (m n)) atTop (𝓝 1) ∧
    Tendsto (fun n => m n + halfWidth (m n)) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, 0 < m n - halfWidth (m n) := by
  have hc : Continuous halfWidth := by unfold halfWidth; fun_prop
  have h0 : halfWidth 1 = 0 := by simp [halfWidth]
  have hw : Tendsto (fun n => halfWidth (m n)) atTop (𝓝 0) := by
    rw [← h0]
    exact hc.continuousAt.tendsto.comp hm
  have hl : Tendsto (fun n => m n - halfWidth (m n)) atTop (𝓝 1) := by
    simpa using hm.sub hw
  refine ⟨hl, ?_, hl.eventually (lt_mem_nhds zero_lt_one)⟩
  simpa using hm.add hw

/-- The radius of iid standard Gaussian coordinates, divided by square root
width, i.e. the normalized Euclidean norm used in H.1. -/
noncomputable def gaussianRadius {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt n

noncomputable def standardProduct (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

theorem gaussianRadius_sq {n : ℕ} (x : Fin n → ℝ) :
    gaussianRadius x ^ 2 = (∑ i, x i ^ 2) / n := by
  rw [gaussianRadius, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]

theorem gaussian_second (n : ℕ) (hn : 0 < n) :
    (∫ x : Fin n → ℝ, gaussianRadius x ^ 2 ∂standardProduct n) = 1 := by
  have h2 : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hg : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,
      integral_id_gaussianReal] at hv
    simpa using hv
  simp_rw [gaussianRadius_sq]
  rw [standardProduct, integral_div, integral_finsetSum]
  · simp only [integral_comp_eval (X := fun _ : Fin n => ℝ) (μ := fun _ => gaussianReal 0 1) (f := fun x : ℝ => x^2) (by fun_prop), hg,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr hn.ne')
  · intro i _
    exact integrable_comp_eval (X := fun _ : Fin n => ℝ) (μ := fun _ => gaussianReal 0 1)
      (i := i) (f := fun x : ℝ => x^2) h2

/-- The Gaussian radius has positive variance in every positive dimension.
Its continuous radius is zero at the origin; since the product law charges
every nonempty open set, a constant-a.e. radius would be constant there too. -/
theorem gaussian_variance (n : ℕ) (hn : 0 < n) :
    let m := ∫ x : Fin n → ℝ, gaussianRadius x ∂standardProduct n
    variance gaussianRadius (standardProduct n) = 1 - m^2 ∧ m^2 < 1 := by
  let : IsProbabilityMeasure (standardProduct n) := by
    unfold standardProduct
    infer_instance
  have hc : Continuous (@gaussianRadius n) := by unfold gaussianRadius; fun_prop
  have h2 := gaussian_second n hn
  have hL : MemLp gaussianRadius 2 (standardProduct n) := by
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    exact Integrable.of_integral_ne_zero (by rw [h2]; exact one_ne_zero)
  have hv : variance gaussianRadius (standardProduct n) =
      1 - (∫ x : Fin n → ℝ, gaussianRadius x ∂standardProduct n)^2 := by
    rw [variance_eq_sub hL]
    change (∫ x : Fin n → ℝ, gaussianRadius x ^ 2 ∂standardProduct n) - _ = _
    rw [h2]
  refine ⟨hv, ?_⟩
  have hnonneg := variance_nonneg gaussianRadius (standardProduct n)
  by_contra! he
  have hzero : variance gaussianRadius (standardProduct n) = 0 := by linarith
  let : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero).isOpenPosMeasure
  let : (standardProduct n).IsOpenPosMeasure := by unfold standardProduct; infer_instance
  have hconst := (hc.ae_eq_iff_eq (μ := standardProduct n) continuous_const).mp
    (ae_eq_integral_of_variance_eq_zero hL hzero)
  have horigin := congrFun hconst (0 : Fin n → ℝ)
  simp [gaussianRadius] at horigin
  change 0 = (∫ x : Fin n → ℝ, gaussianRadius x ∂standardProduct n) at horigin
  rw [← horigin] at he
  norm_num at he

/-- The two concrete radial laws have exactly the same first and second
moments and variance at each positive width. The half-width has positive
length at all these widths; interpreting the whole interval as positive
radii further requires its lower endpoint to be positive, as in H.1. -/
theorem matched_radial_moments (n : ℕ) (hn : 0 < n) :
    let m := ∫ x : Fin n → ℝ, gaussianRadius x ∂standardProduct n
    let U := uniformShell m (halfWidth m)
    (∫ x, x ∂U) = m ∧
    (∫ x, x^2 ∂U) = (∫ x : Fin n → ℝ, gaussianRadius x^2 ∂standardProduct n) ∧
    variance (fun x : ℝ => x) U = variance gaussianRadius (standardProduct n) := by
  dsimp only
  obtain ⟨hv, hm⟩ := gaussian_variance n hn
  obtain ⟨ha, hs, hu⟩ := matched_uniform_moments hm
  exact ⟨ha, hs.trans (gaussian_second n hn).symm, hu.trans hv.symm⟩

/-- The real constant that controls the variance of the squared radius at every width. -/
noncomputable def squareVariance : ℝ := variance (fun t : ℝ => t^2) (gaussianReal 0 1)

theorem squareGaussian_memLp : MemLp (fun t : ℝ => t^2) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have h4 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow'
      (p := 4)
  simpa only [id_eq, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4), ← pow_mul] using h4

theorem gaussianRadius_sq_variance (n : ℕ) (hn : 0 < n) :
    variance (fun x : Fin n → ℝ => gaussianRadius x ^ 2) (standardProduct n) =
      squareVariance / n := by
  let S : (Fin n → ℝ) → ℝ := ∑ i : Fin n, fun x => (x i)^2
  have hS : variance S (standardProduct n) = n * squareVariance := by
    have h := variance_sum_pi (Ω := fun _ : Fin n => ℝ) (μ := fun _ => gaussianReal 0 1)
      (X := fun _ : Fin n => fun t : ℝ => t^2) (fun _ => squareGaussian_memLp)
    simpa only [S, standardProduct, squareVariance, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using h
  have eqS : (fun x : Fin n → ℝ => gaussianRadius x ^ 2) = fun x => S x * (n : ℝ)⁻¹ := by
    ext x
    simp [gaussianRadius_sq, S, div_eq_mul_inv]
  rw [eqS, variance_mul_const, hS]
  have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem gaussian_mean_bounds (n : ℕ) (hn : 0 < n) :
    let m := ∫ x : Fin n → ℝ, gaussianRadius x ∂standardProduct n
    1 - squareVariance / n ≤ m ∧ m ≤ 1 := by
  let μ := standardProduct n
  let r := @gaussianRadius n
  let : IsProbabilityMeasure μ := by unfold μ standardProduct; infer_instance
  have hc : Continuous r := by unfold r gaussianRadius; fun_prop
  have h2 : (∫ x, r x ^ 2 ∂μ) = 1 := gaussian_second n hn
  have hvar : variance (fun x => r x ^ 2) μ = squareVariance / n := gaussianRadius_sq_variance n hn
  have hcost : (∫ x, (r x ^ 2 - 1)^2 ∂μ) = squareVariance / n := by
    rw [variance_eq_integral (X := fun x => r x ^ 2) ((hc.pow 2).aemeasurable), h2] at hvar
    exact hvar
  have hL : MemLp r 2 μ := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    (Integrable.of_integral_ne_zero (h2.trans_ne one_ne_zero))
  have hLi : Integrable r μ := hL.integrable (by norm_num)
  have hL2 : MemLp (fun x => r x ^ 2) 2 μ := by
    have hcoord : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => (x i)^2) 2 μ := by
      intro i
      exact squareGaussian_memLp.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
    have hs := memLp_finsetSum' Finset.univ (fun i _ => hcoord i)
    have hf := hs.mul_const (n : ℝ)⁻¹
    simpa only [Finset.sum_apply, r, gaussianRadius_sq, div_eq_mul_inv] using hf
  have hInt : Integrable (fun x => (r x ^ 2 - 1)^2) μ :=
    (hL2.sub (memLp_const 1)).integrable_sq
  have hfilter : ∀ x, (1 : ℝ) - r x ≤ ((r x^2 - 1)^2 - (r x^2 - 1)) / 2 := by
    intro x
    have hp : 0 ≤ r x := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    have hprod := mul_nonneg (sq_nonneg (r x - 1))
      (mul_nonneg hp (show 0 ≤ r x + 2 by linarith))
    nlinarith
  have hdiff : Integrable (fun x => r x^2 - 1) μ := hL.integrable_sq.sub (integrable_const 1)
  have him := integral_mono ((integrable_const (μ := μ) 1).sub hLi)
    ((hInt.sub (hL.integrable_sq.sub (integrable_const 1))).div_const 2) hfilter
  simp only [Pi.sub_apply] at him
  rw [integral_sub (integrable_const 1) hLi, integral_div,
    integral_sub hInt hdiff,
    integral_sub hL.integrable_sq (integrable_const 1), hcost, h2] at him
  simp only [integral_const, probReal_univ, one_smul, sub_self, sub_zero] at him
  have hpos := variance_nonneg (fun t : ℝ => t^2) (gaussianReal 0 1)
  have hquot : 0 ≤ squareVariance / n := div_nonneg hpos (Nat.cast_nonneg _)
  have hm := (gaussian_variance n hn).2
  change (∫ x, r x ∂μ)^2 < 1 at hm
  change 1 - squareVariance / n ≤ (∫ x, r x ∂μ) ∧ (∫ x, r x ∂μ) ≤ 1
  constructor
  · linarith
  · nlinarith [sq_nonneg ((∫ x, r x ∂μ) - 1)]

theorem gaussian_mean_tendsto :
    Tendsto (fun n : ℕ => ∫ x : Fin n → ℝ, gaussianRadius x ∂standardProduct n) atTop (𝓝 1) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) squareVariance
  have hl : Tendsto (fun n : ℕ => 1 - squareVariance / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (gaussian_mean_bounds n hn).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (gaussian_mean_bounds n hn).2

theorem gaussian_shell_endpoints :
    let m := fun n : ℕ => ∫ x : Fin n → ℝ, gaussianRadius x ∂standardProduct n
    Tendsto (fun n => m n - halfWidth (m n)) atTop (𝓝 1) ∧
    Tendsto (fun n => m n + halfWidth (m n)) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, 0 < m n - halfWidth (m n) :=
  endpoints_tendsto gaussian_mean_tendsto

/-- The fourth raw moment of a real N(0,1), from four derivatives of its mgf. -/
theorem gaussian_fourth : (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  let e : ℝ → ℝ := fun t => Real.exp (t^2/2)
  have he (t : ℝ) : HasDerivAt e (t * e t) t := by
    convert! (((hasDerivAt_id t).pow 2).div_const 2).exp using 1
    dsimp [e]
    ring
  have h1 : deriv e = fun t => t * e t := funext fun t => (he t).deriv
  have h2 : deriv (fun t => t * e t) = fun t => (1 + t^2) * e t := by
    ext t
    change deriv (id * e) t = _
    rw [((hasDerivAt_id t).mul (he t)).deriv]
    dsimp
    ring
  have h3 : deriv (fun t => (1 + t^2) * e t) = fun t => (3*t + t^3) * e t := by
    ext t
    have hpoly : HasDerivAt (fun u : ℝ => 1 + u^2) (2*t) t := by
      convert! (hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).pow 2) using 1
      dsimp
      ring
    change deriv ((fun u : ℝ => 1 + u^2) * e) t = _
    rw [(hpoly.mul (he t)).deriv]
    ring
  have h4 : deriv (fun t => (3*t + t^3) * e t) 0 = 3 := by
    have hpoly : HasDerivAt (fun u : ℝ => 3*u + u^3) 3 0 := by
      convert! ((hasDerivAt_id (0 : ℝ)).const_mul 3).add ((hasDerivAt_id (0 : ℝ)).pow 3)
        using 1
      norm_num
    change deriv ((fun u : ℝ => 3*u + u^3) * e) 0 = _
    rw [(hpoly.mul (he 0)).deriv]
    norm_num [e]
  have hmgf : mgf (fun x : ℝ => x) (gaussianReal 0 1) = e := by
    rw [mgf_fun_id_gaussianReal]
    simp [e]
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  change iteratedDeriv 4 _ (0 : ℝ) = ∫ x : ℝ, x^4 ∂gaussianReal 0 1 at h
  rw [← h, hmgf]
  rw [show iteratedDeriv 4 e = deriv (iteratedDeriv 3 e) from iteratedDeriv_succ (n := 3),
    show iteratedDeriv 3 e = deriv (iteratedDeriv 2 e) from iteratedDeriv_succ (n := 2),
    show iteratedDeriv 2 e = deriv (iteratedDeriv 1 e) from iteratedDeriv_succ (n := 1),
    iteratedDeriv_one, h1, h2, h3, h4]

theorem squareVariance_eq_two : squareVariance = 2 := by
  have h2 : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,
      integral_id_gaussianReal] at hv
    simpa using hv
  rw [squareVariance, variance_eq_sub squareGaussian_memLp]
  change (∫ x : ℝ, (x^2)^2 ∂gaussianReal 0 1) - _ = _
  simp_rw [← pow_mul]
  rw [gaussian_fourth, h2]
  norm_num

end MuonOutlier.RadialMoments
