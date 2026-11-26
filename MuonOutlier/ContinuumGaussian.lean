import MuonOutlier.LargeBudget

/-! Continuous-spectrum KKT parameter and quantitative stability for I.1. -/
namespace MuonOutlier.ContinuumGaussian
open Set Real MeasureTheory Filter
open scoped Topology NNReal
open MuonOutlier.BlockDual

/-- Write the multiplier as α=q²; w(qt) is the root appearing in I.1. -/
noncomputable def w (d : ℝ) := (1+sqrt (1+4*d^2))/2

theorem w_properties (d : ℝ) : 1 ≤ w d ∧ w d^2-w d = d^2 ∧ |d| ≤ w d ∧ w d ≤ 1+|d| := by
  have hr : 1 ≤ sqrt (1+4*d^2) := by simpa using sqrt_le_sqrt (by nlinarith [sq_nonneg d] : (1:ℝ) ≤ 1+4*d^2)
  have hsq := Real.sq_sqrt (by nlinarith [sq_nonneg d] : 0 ≤ 1+4*d^2)
  have ha := abs_nonneg d
  have h1 : 2*|d| ≤ sqrt (1+4*d^2) := (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp (by nlinarith [sq_abs d])
  have h2 : sqrt (1+4*d^2) ≤ 1+2*|d| := (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp (by nlinarith [sq_abs d])
  unfold w; exact ⟨by linarith,by nlinarith,by linarith,by linarith⟩

theorem w_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : w x < w y := by
  have hh := Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg x] : 0 ≤ 1+4*x^2)
    (by nlinarith [sq_lt_sq' (by linarith : -y < x) h] : 1+4*x^2 < 1+4*y^2)
  unfold w;linarith

theorem w_lipschitz (x y : ℝ) : |w x-w y| ≤ |x-y| := by
  have h (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : w t-w s ≤ t-s := by
    have hp := w_properties s
    have ht := w_properties t
    have hw : s ≤ w s-1/2 := by
      change s ≤ (1+sqrt (1+4*s^2))/2-1/2
      have h0 : 2*s ≤ sqrt (1+4*s^2) := (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
        (by nlinarith [Real.sq_sqrt (by nlinarith [sq_nonneg s] : 0 ≤ 1+4*s^2)])
      linarith
    by_contra! hh
    nlinarith [mul_pos (show 0 < w t-(w s+t-s) by linarith) (show 0 < w t+(w s+t-s)-1 by linarith),
      mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hst)]
  have he (t : ℝ) : w |t| = w t := by simp [w]
  have hmon {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : w s ≤ w t :=
    hst.eq_or_lt.elim (fun he => he ▸ le_rfl) (fun hl => (w_strict hs hl).le)
  have hh : |w (abs x)-w (abs y)| ≤ |(abs x-abs y)| := by
    rcases le_total |x| |y| with hx | hy
    · rw [abs_of_nonpos (sub_nonpos.mpr (hmon (abs_nonneg _) hx)),abs_of_nonpos (sub_nonpos.mpr hx)]
      linarith [h _ _ (abs_nonneg x) hx]
    · simpa only [abs_of_nonneg (sub_nonneg.mpr (hmon (abs_nonneg _) hy)),abs_of_nonneg (sub_nonneg.mpr hy)] using
        h _ _ (abs_nonneg y) hy
  rw [he,he] at hh
  exact hh.trans (abs_abs_sub_abs_le_abs_sub x y)

theorem rate_lipschitz {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |radialRate x-radialRate y| ≤ |x-y|/2 := by
  have h {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : 0 ≤ radialRate t-radialRate s ∧ radialRate t-radialRate s ≤ (t-s)/2 := by
    refine ⟨sub_nonneg.mpr (hst.eq_or_lt.elim (fun he => he ▸ le_rfl) (fun hl => (radialRate_strict hs hl).le)),?_⟩
    unfold radialRate;linarith [Real.log_le_log (zero_lt_one.trans_le hs) hst]
  rcases le_total x y with hxy | hyx
  · obtain ⟨ha,hb⟩ := h hx hxy
    rw [abs_of_nonpos (by linarith : radialRate x-radialRate y ≤ 0),abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  · obtain ⟨ha,hb⟩ := h hy hyx
    simpa only [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr hyx)] using hb

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def budget (a : Ω → ℝ) (q : ℝ) := ∫ z, radialRate (w (q*a z)) ∂μ

theorem w_integrable {a : Ω → ℝ} (ha : Integrable a μ) (q : ℝ) :
    Integrable (fun z => w (q*a z)) μ := by
  apply ((integrable_const (1:ℝ)).add (ha.abs.const_mul |q|)).mono' _ _
  · dsimp [w];fun_prop
  · filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (w_properties _).1)]
    simpa [abs_mul] using (w_properties (q*a z)).2.2.2

theorem rate_integrable {a : Ω → ℝ} (ha : Integrable a μ) (q : ℝ) :
    Integrable (fun z => radialRate (w (q*a z))) μ := by
  apply (w_integrable μ ha q).mono' _ _
  · have hm : Measurable (fun t : ℝ => radialRate (w (q*t))) := by unfold radialRate w;fun_prop
    exact (hm.comp_aemeasurable ha.aemeasurable).aestronglyMeasurable
  · filter_upwards [] with z
    let v := w (q*a z)
    have h1 : 1 ≤ v := (w_properties _).1
    have hp := zero_lt_one.trans_le h1
    change ‖radialRate v‖ ≤ v
    unfold radialRate;rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [Real.log_le_sub_one_of_pos hp,Real.log_nonneg h1]

theorem budget_stability {a c : Ω → ℝ} (ha : Integrable a μ) (hc : Integrable c μ) (q : ℝ) :
    |budget μ a q-budget μ c q| ≤ |q|/2 * ∫ z, |a z-c z| ∂μ := by
  let d := fun z => radialRate (w (q*a z))-radialRate (w (q*c z))
  have hd : Integrable d μ := (rate_integrable μ ha q).sub (rate_integrable μ hc q)
  have hp z : |d z| ≤ |q|/2*|a z-c z| := by
    apply (rate_lipschitz (w_properties _).1 (w_properties _).1).trans
    have h := w_lipschitz (q*a z) (q*c z)
    rw [← mul_sub,abs_mul] at h;linarith
  unfold budget
  rw [← integral_sub (rate_integrable μ ha q) (rate_integrable μ hc q),← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans (integral_mono hd.abs ((ha.sub hc).abs.const_mul _) hp)

theorem budget_parameter_bound {a : Ω → ℝ} (ha : Integrable a μ) (p q : ℝ) :
    |budget μ a p-budget μ a q| ≤ (∫ z, |a z| ∂μ)/2*|p-q| := by
  let d := fun z => radialRate (w (p*a z))-radialRate (w (q*a z))
  have hd : Integrable d μ := (rate_integrable μ ha p).sub (rate_integrable μ ha q)
  have hp z : |d z| ≤ |p-q|/2*|a z| := by
    apply (rate_lipschitz (w_properties _).1 (w_properties _).1).trans
    have h := w_lipschitz (p*a z) (q*a z)
    rw [← sub_mul,abs_mul] at h;linarith
  unfold budget
  rw [← integral_sub (rate_integrable μ ha p) (rate_integrable μ ha q),
    show (∫ z, |a z| ∂μ)/2*|p-q| = |p-q|/2*(∫ z, |a z| ∂μ) by ring,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono hd.abs (ha.abs.const_mul _) hp)

theorem budget_strict {a : Ω → ℝ} (ha : Integrable a μ) (hpos : ∀ᵐ z ∂μ, 0 < a z) :
    StrictMonoOn (budget μ a) (Ici 0) := by
  intro p hp q hq hpq
  let f := fun z => radialRate (w (q*a z))-radialRate (w (p*a z))
  have hf : Integrable f μ := (rate_integrable μ ha q).sub (rate_integrable μ ha p)
  have hl : ∀ᵐ z ∂μ, 0 < f z := hpos.mono (fun _ hz => sub_pos.mpr (radialRate_strict
    (w_properties _).1 (w_strict (mul_nonneg hp hz.le) (mul_lt_mul_of_pos_right hpq hz))))
  have hsupport : Function.support f =ᵐ[μ] univ := hl.mono (fun z h => by simp [Function.mem_support,h.ne'])
  have hprob : 0 < μ (Function.support f) := by rw [measure_congr hsupport,measure_univ];exact zero_lt_one
  have hI := (integral_pos_iff_support_of_nonneg_ae (hl.mono (fun _ h => h.le)) hf).mpr hprob
  simpa only [f,integral_sub (rate_integrable μ ha q) (rate_integrable μ ha p),sub_pos,budget] using hI

/-- The Gaussian budget is strictly increasing if the normalized profile
is nonnegative. Zeros contribute nothing to the increment. -/
theorem budget_strict_nonnegative {a : Ω → ℝ} (ha : Integrable a μ)
    (hn : ∀ᵐ z ∂μ, 0 ≤ a z) (havg : ∫ z, a z ∂μ = 1) :
    StrictMonoOn (budget μ a) (Ici 0) := by
  intro p hp q _ hpq
  let f := fun z => radialRate (w (q*a z))-radialRate (w (p*a z))
  have hf : Integrable f μ := (rate_integrable μ ha q).sub (rate_integrable μ ha p)
  have hstrict (z : Ω) (hz : 0 < a z) : 0 < f z := sub_pos.mpr
    (radialRate_strict (w_properties _).1
      (w_strict (mul_nonneg hp hz.le) (mul_lt_mul_of_pos_right hpq hz)))
  have hnon : ∀ᵐ z ∂μ, 0 ≤ f z := by
    filter_upwards [hn] with z hz
    rcases hz.eq_or_lt with h|h
    · simp [f, ← h]
    · exact (hstrict z h).le
  have hsa : 0 < μ (Function.support a) :=
    (integral_pos_iff_support_of_nonneg_ae hn ha).mp (by linarith)
  have hs : Function.support a ≤ᵐ[μ] Function.support f := by
    filter_upwards [hn] with z hz
    exact fun (ha' : a z ≠ 0) => (hstrict z (lt_of_le_of_ne hz ha'.symm)).ne'
  have hI := (integral_pos_iff_support_of_nonneg_ae hnon hf).mpr
    (hsa.trans_le (measure_mono_ae hs))
  simpa only [f,integral_sub (rate_integrable μ ha q) (rate_integrable μ ha p),sub_pos,budget] using hI

theorem budget_parameter_nonnegative {a : Ω → ℝ} (ha : Integrable a μ) (hn : ∀ᵐ z ∂μ, 0 ≤ a z)
    (havg : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) :
    ∃! q : ℝ, 0 < q ∧ budget μ a q = b := by
  have hzero : budget μ a 0 = 0 := by simp [budget,w,radialRate]
  have hm := budget_strict_nonnegative μ ha hn havg
  have hct : Continuous (budget μ a) := by
    let C : ℝ≥0 := ⟨(∫ z, |a z| ∂μ)/2,div_nonneg (integral_nonneg (fun z => abs_nonneg (a z))) (by norm_num)⟩
    apply LipschitzWith.continuous (K := C)
    apply LipschitzWith.of_dist_le_mul
    intro p q;exact budget_parameter_bound μ ha p q
  let M := 4*b+4
  have hM : 0 < M := by dsimp [M];linarith
  have hlower : b ≤ budget μ a M := by
    have hl (z : Ω) : M*a z/4-1/2 ≤ radialRate (w (M*a z)) := by
      let v := w (M*a z)
      have hv := (w_properties (M*a z)).1
      have h1 := (le_abs_self (M*a z)).trans (w_properties (M*a z)).2.2.1
      have hp := zero_lt_one.trans_le hv
      have hlog := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 2))
      rw [Real.log_div hp.ne' (by norm_num : (2:ℝ) ≠ 0)] at hlog
      unfold radialRate; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hi := integral_mono (((ha.const_mul M).div_const 4).sub (integrable_const _)) (rate_integrable μ ha M) hl
    change (∫ z, (M*a z/4-1/2) ∂μ) ≤ _ at hi
    rw [integral_sub ((ha.const_mul M).div_const _) (integrable_const _),integral_div,integral_const_mul,havg,integral_const] at hi
    simp only [probReal_univ,one_smul,mul_one] at hi
    change M/4-1/2 ≤ budget μ a M at hi
    dsimp [M] at hi;linarith
  obtain ⟨q,hqr,he⟩ := intermediate_value_Icc hM.le hct.continuousOn
    (show b ∈ Icc (budget μ a 0) (budget μ a M) from ⟨hzero.trans_le hb.le,hlower⟩)
  have hqp : 0 < q := lt_of_le_of_ne hqr.1 (by rintro rfl;linarith)
  exact ⟨q,⟨hqp,he⟩,fun k hk => hm.injOn hk.1.le hqp.le (hk.2.trans he.symm)⟩

theorem budget_parameter {a : Ω → ℝ} (ha : Integrable a μ) (hpos : ∀ᵐ z ∂μ, 0 < a z)
    (havg : ∫ z, a z ∂μ = 1) {b : ℝ} (hb : 0 < b) :
    ∃! q : ℝ, 0 < q ∧ budget μ a q = b :=
  budget_parameter_nonnegative μ ha (hpos.mono fun _ h => h.le) havg hb

end MuonOutlier.ContinuumGaussian
