import MuonOutlier.ContinuumGaussian

/-! Stability of the continuous-spectrum Gaussian budget multiplier and
its gain under positive mean-one L¹ approximations, including dyadic means. -/
namespace MuonOutlier.ContinuumGaussian
open Set Real MeasureTheory Filter
open scoped Topology NNReal
open MuonOutlier.BlockDual
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def multiplier_nonnegative {a : Ω → ℝ} (ha : Integrable a μ) (hp : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hmean : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) : ℝ :=
  (budget_parameter_nonnegative μ ha hp hmean hb).exists.choose

theorem multiplier_nonnegative_spec {a : Ω → ℝ} (ha : Integrable a μ) (hp : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hmean : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) :
    let q := multiplier_nonnegative μ ha hp hmean hb
    0 < q ∧ budget μ a q = b :=
  (budget_parameter_nonnegative μ ha hp hmean hb).exists.choose_spec

noncomputable def multiplier {a : Ω → ℝ} (ha : Integrable a μ) (hp : ∀ᵐ x ∂μ, 0 < a x)
    (hmean : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) : ℝ :=
  (budget_parameter μ ha hp hmean hb).exists.choose

theorem multiplier_spec {a : Ω → ℝ} (ha : Integrable a μ) (hp : ∀ᵐ x ∂μ, 0 < a x)
    (hmean : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) :
    let q := multiplier μ ha hp hmean hb
    0 < q ∧ budget μ a q = b :=
  (budget_parameter μ ha hp hmean hb).exists.choose_spec

noncomputable def profile (α t : ℝ) := (1+sqrt (1+4*α*t^2))/2

theorem profile_square (q t : ℝ) : profile (q^2) t = w (q*t) := by unfold profile w;ring_nf

/-- The unique multiplier in the exact α-parameterization of the paper. -/
theorem unique_alpha_nonnegative {a : Ω → ℝ} (ha : Integrable a μ) (hp : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hmean : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) :
    ∃! α : ℝ, 0 < α ∧ (∫ z, radialRate (profile α (a z)) ∂μ) = b := by
  let q := multiplier_nonnegative μ ha hp hmean hb
  obtain ⟨hqp,hq⟩ := multiplier_nonnegative_spec μ ha hp hmean hb
  refine ⟨q^2,⟨sq_pos_of_pos hqp,?_⟩,?_⟩
  · simpa only [profile_square,budget] using hq
  · rintro α ⟨hα,he⟩
    have hl : budget μ a (sqrt α) = b := by
      have hh := Real.sq_sqrt hα.le
      have hid (z : Ω) : profile α (a z) = w (sqrt α*a z) := by simpa only [hh] using profile_square (sqrt α) (a z)
      simpa only [budget,hid] using he
    have hsame := (budget_parameter_nonnegative μ ha hp hmean hb).unique ⟨sqrt_pos_of_pos hα,hl⟩ ⟨hqp,hq⟩
    exact (Real.sq_sqrt hα.le).symm.trans (congrArg (fun v : ℝ => v^2) hsame)

theorem unique_alpha {a : Ω → ℝ} (ha : Integrable a μ) (hp : ∀ᵐ x ∂μ, 0 < a x)
    (hmean : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) :
    ∃! α : ℝ, 0 < α ∧ (∫ z, radialRate (profile α (a z)) ∂μ) = b :=
  unique_alpha_nonnegative μ ha (hp.mono fun _ h => h.le) hmean hb

/-- L¹ stability of the averaged pointwise root, with varying parameter. -/
theorem root_means_bound {a c : Ω → ℝ} (ha : Integrable a μ) (hc : Integrable c μ) (q p : ℝ) :
    |(∫ z, w (q*c z) ∂μ)-(∫ z, w (p*a z) ∂μ)| ≤
      |q| *(∫ z, |c z-a z| ∂μ)+|q-p| *(∫ z, |a z| ∂μ) := by
  let d := fun z => w (q*c z)-w (p*a z)
  have hd : Integrable d μ := (w_integrable μ hc q).sub (w_integrable μ ha p)
  have hfi : Integrable (fun z => |q| *|c z-a z|+|q-p| *|a z|) μ :=
    ((hc.sub ha).abs.const_mul _).add (ha.abs.const_mul _)
  have hh z : |d z| ≤ |q| *|c z-a z|+|q-p| *|a z| := by
    apply (w_lipschitz _ _).trans
    have h := abs_sub_le (q*c z) (q*a z) (p*a z)
    simpa only [← mul_sub,← sub_mul,abs_mul] using h
  rw [← integral_sub (w_integrable μ hc q) (w_integrable μ ha p)]
  have h := abs_integral_le_integral_abs.trans (integral_mono hd.abs hfi hh)
  have h1 : Integrable (fun z => |q| * |c z-a z|) μ := (hc.sub ha).abs.const_mul _
  have h2 : Integrable (fun z => |q-p| * |a z|) μ := ha.abs.const_mul _
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul] at h
  exact h

theorem gain_identity {a : Ω → ℝ} (ha : Integrable a μ) {q : ℝ} (hq : 0 < q) :
    Integrable (fun z => (a z)^2/w (q*a z)) μ ∧
    (∫ z, (a z)^2/w (q*a z) ∂μ) = ((∫ z, w (q*a z) ∂μ)-1)/q^2 := by
  have he (z : Ω) : (a z)^2/w (q*a z) = (w (q*a z)-1)/q^2 := by
    have h := (w_properties (q*a z)).2.1
    have hp : 0 < w (q*a z) := zero_lt_one.trans_le (w_properties _).1
    apply (div_eq_div_iff hp.ne' (pow_ne_zero _ hq.ne')).mpr
    nlinarith
  have hi := ((w_integrable μ ha q).sub (integrable_const (1:ℝ))).div_const (q^2)
  constructor
  · exact hi.congr (Eventually.of_forall (fun z => (he z).symm))
  · simp only [he,integral_div,integral_sub (w_integrable μ ha q) (integrable_const (1:ℝ)),
      integral_const,probReal_univ,one_smul]

theorem budget_approximation_nonnegative {a : Ω → ℝ} (ha : Integrable a μ) (hap : ∀ᵐ z ∂μ, 0 ≤ a z)
    (hmean : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Integrable (A n) μ) (hAp : ∀ n, ∀ᵐ z ∂μ, 0 ≤ A n z) (hm : ∀ n, ∫ z, A n z ∂μ = 1)
    (happrox : Tendsto (fun n => ∫ z, |A n z-a z| ∂μ) atTop (𝓝 0)) :
    let q := multiplier_nonnegative μ ha hap hmean hb
    let qn := fun n => multiplier_nonnegative μ (hA n) (hAp n) (hm n) hb
    Tendsto (fun n => (qn n)^2) atTop (𝓝 (q^2)) ∧
    Tendsto (fun n => sqrt (∫ z, (A n z)^2/profile ((qn n)^2) (A n z) ∂μ)) atTop
      (𝓝 (sqrt (∫ z, (a z)^2/profile (q^2) (a z) ∂μ))) := by
  let q := multiplier_nonnegative μ ha hap hmean hb
  let qn := fun n => multiplier_nonnegative μ (hA n) (hAp n) (hm n) hb
  obtain ⟨hqp,hqe⟩ := multiplier_nonnegative_spec μ ha hap hmean hb
  have hqr n := multiplier_nonnegative_spec μ (hA n) (hAp n) (hm n) hb
  have ht (p : ℝ) : Tendsto (fun n => budget μ (A n) p) atTop (𝓝 (budget μ a p)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => budget_stability μ (hA n) ha p)
    simpa using happrox.const_mul (|p|/2)
  have hmono := budget_strict_nonnegative μ ha hap hmean
  have hmon n := budget_strict_nonnegative μ (hA n) (hAp n) (hm n)
  have hq : Tendsto qn atTop (𝓝 q) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      by_cases hc0 : c < 0
      · exact Eventually.of_forall (fun n => hc0.trans (hqr n).1)
      have hc' : budget μ a c < b := (hmono (le_of_not_gt hc0) hqp.le hc).trans_eq hqe
      filter_upwards [(ht c).eventually_lt_const hc'] with n hn
      exact lt_of_not_ge (fun h => (not_le_of_gt hn) ((hqr n).2 ▸ (hmon n).monotoneOn (hqr n).1.le (le_of_not_gt hc0) h))
    · intro c hc
      have hc0 : 0 ≤ c := hqp.le.trans hc.le
      have hc' : b < budget μ a c := hqe ▸ hmono hqp.le hc0 hc
      filter_upwards [(ht c).eventually_const_lt hc'] with n hn
      exact lt_of_not_ge (fun h => (not_le_of_gt hn) ((hqr n).2 ▸ (hmon n).monotoneOn hc0 (hqr n).1.le h))
  have hW : Tendsto (fun n => ∫ z, w (qn n*A n z) ∂μ) atTop (𝓝 (∫ z, w (q*a z) ∂μ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => root_means_bound μ ha (hA n) (qn n) q)
    simpa using (hq.abs.mul happrox).add ((hq.sub (tendsto_const_nhds (x := q))).abs.mul_const (∫ z, |a z| ∂μ))
  refine ⟨hq.pow 2,?_⟩
  simp only [profile_square, (gain_identity μ ha hqp).2,fun n => (gain_identity μ (hA n) (hqr n).1).2]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp (((hW.sub_const 1).div (hq.pow 2) (pow_ne_zero _ hqp.ne')))

theorem positive_budget_approximation {a : Ω → ℝ} (ha : Integrable a μ) (hap : ∀ᵐ z ∂μ, 0 < a z)
    (hmean : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Integrable (A n) μ) (hAp : ∀ n, ∀ᵐ z ∂μ, 0 < A n z) (hm : ∀ n, ∫ z, A n z ∂μ = 1)
    (happrox : Tendsto (fun n => ∫ z, |A n z-a z| ∂μ) atTop (𝓝 0)) :
    let q := multiplier μ ha hap hmean hb
    let qn := fun n => multiplier μ (hA n) (hAp n) (hm n) hb
    Tendsto (fun n => (qn n)^2) atTop (𝓝 (q^2)) ∧
    Tendsto (fun n => sqrt (∫ z, (A n z)^2/profile ((qn n)^2) (A n z) ∂μ)) atTop
      (𝓝 (sqrt (∫ z, (a z)^2/profile (q^2) (a z) ∂μ))) :=
  budget_approximation_nonnegative μ ha (hap.mono fun _ h => h.le) hmean hb A hA
    (fun n => (hAp n).mono fun _ h => h.le) hm happrox

end MuonOutlier.ContinuumGaussian
