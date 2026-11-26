import MuonOutlier.BlockDual
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Finite probability estimates underlying Lemma G.2. A normalized chi-square
with k degrees of freedom has shape k/2 and rate n/2. Gamma measures and their
finite product are used explicitly, rather than an abstract density bound. -/

namespace MuonOutlier.BlockProbability

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped BigOperators ENNReal
open MuonOutlier.BlockDual

/-- Changing a gamma rate keeps its shape and multiplies its actual density
by an explicitly affine exponential on the positive half-line. -/
theorem gamma_density_tilt {a r t x : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : 0 ≤ x) :
    gammaPDF a r x = ENNReal.ofReal (exp (a*log (r/t)+(t-r)*x)) * gammaPDF a t x := by
  rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  rw [rpow_def_of_pos hr, rpow_def_of_pos ht, Real.log_div hr.ne' ht.ne']
  have he : exp (a * (log r-log t)+(t-r)*x) * exp (log t*a) * exp (-(t*x)) =
      exp (log r*a) * exp (-(r*x)) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  linear_combination (norm := ring_nf) - (x ^ (a-1) / Gamma a) * he

/-- Restricting the exact likelihood ratio to a measurable event bounds its
probability under one gamma law by its probability under a second one. -/
theorem gamma_event_lower {a r t ℓ : ℝ} {S : Set ℝ} (hr : 0 < r) (ht : 0 < t)
    (hS : MeasurableSet S) (h : ∀ x ∈ S, 0 ≤ x ∧ ℓ ≤ a*log (r/t)+(t-r)*x) :
    ENNReal.ofReal (exp ℓ) * gammaMeasure a t S ≤ gammaMeasure a r S := by
  rw [gammaMeasure, gammaMeasure, withDensity_apply _ hS, withDensity_apply _ hS,
    ← lintegral_const_mul _ (show Measurable (gammaPDF a t) from (measurable_gammaPDFReal _ _).ennreal_ofReal)]
  apply setLIntegral_mono' hS
  intro x hx
  rw [gamma_density_tilt hr ht (h x hx).1]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h x hx).2)) bot_le

/-- The negative log likelihood at the center is exactly the single-block
rate at finite dimension fraction q=k/n. For x within δ of z the change
is bounded by the absolute likelihood slope times δ. -/
theorem tilt_on_interval {n q z δ x : ℝ} (hn : 0 < n) (hq : 0 < q) (hz : 0 < z)
    (hδ : δ < z) (hx : x ∈ Icc (z-δ) (z+δ)) :
    0 ≤ x ∧
      -(n/2)*(z-q-q*log (z/q) + |q/z-1| *δ) ≤
        (n*q/2)*log ((n/2)/(n*q/(2*z))) + (n*q/(2*z)-n/2)*x := by
  have hdiv : (n/2)/(n*q/(2*z))=z/q := by field_simp [hn.ne', hq.ne', hz.ne']
  rw [hdiv]
  have he : (n*q/(2*z)-n/2)*x =
      n/2*(q-z) + n/2*(q/z-1)*(x-z) := by field_simp [hz.ne']; ring
  rw [he]
  have hdev : |x-z| ≤ δ := by rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh := neg_abs_le ((q/z-1)*(x-z))
  rw [abs_mul] at hh
  have hh' := mul_le_mul_of_nonneg_left hdev (abs_nonneg (q/z-1))
  refine ⟨by linarith [hx.1], ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (le_trans (neg_le_neg hh') hh) hn.le]

/-- Product law of the independent gamma coordinates at width n.
The tilted version uses the rates n q_i/(2z_i) and hence has means z_i. -/
noncomputable def blockLaw {ι : Type*} [Fintype ι] (n : ℝ) (q r : ι → ℝ) :
    Measure (ι → ℝ) := Measure.pi (fun i => gammaMeasure (n*q i/2) (r i))

/-- A genuine finite-width probability lower bound for an interior
rectangle, in terms of its mass under the product gamma law tilted to z.
The leading exponent uses the finite-width rate L_q itself. -/
theorem block_box_lower {ι : Type*} [Fintype ι] {n δ : ℝ} {q z : ι → ℝ}
    (hn : 0 < n) (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 < z i) (hδ : ∀ i, δ < z i) :
    let B := univ.pi (fun i => Icc (z i-δ) (z i+δ))
    ENNReal.ofReal (exp (-n*(gaussianRate q z + δ/2 * ∑ i, |q i/z i-1|))) *
      blockLaw n q (fun i => n*q i/(2*z i)) B ≤ blockLaw n q (fun _ => n/2) B := by
  let S := fun i => Icc (z i-δ) (z i+δ)
  let t := fun i => n*q i/(2*z i)
  let ℓ := fun i => -(n/2)*(z i-q i-q i*log (z i/q i)+|q i/z i-1| *δ)
  have ht i : 0 < t i := div_pos (mul_pos hn (hq i)) (mul_pos (by norm_num) (hz i))
  have hr : 0 < n/2 := by positivity
  have ha i : 0 < n*q i/2 := div_pos (mul_pos hn (hq i)) (by norm_num)
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (n*q i/2) (n/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) hr
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (n*q i/2) (t i)) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (ht i)
  have hcmp i : ENNReal.ofReal (exp (ℓ i)) * gammaMeasure (n*q i/2) (t i) (S i) ≤
      gammaMeasure (n*q i/2) (n/2) (S i) :=
    gamma_event_lower hr (ht i) measurableSet_Icc
      (fun _ hx => tilt_on_interval hn (hq i) (hz i) (hδ i) hx)
  have hsum : (∑ i, ℓ i) = -n*(gaussianRate q z + δ/2 * ∑ i, |q i/z i-1|) := by
    simp only [ℓ, gaussianRate, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  dsimp only
  change _ * (Measure.pi (fun i => gammaMeasure (n*q i/2) (t i))) (univ.pi S) ≤
    (Measure.pi (fun i => gammaMeasure (n*q i/2) (n/2))) (univ.pi S)
  rw [Measure.pi_pi, Measure.pi_pi, ← hsum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos (ℓ i)).le), ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => hcmp i)


/-- An upper bound on the log likelihood on an event controls its actual
probability, since the comparison gamma law has mass one. -/
theorem gamma_event_upper {a r t c : ℝ} {S : Set ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t)
    (hS : MeasurableSet S) (h : ∀ x ∈ S, 0 ≤ x → a*log (r/t)+(t-r)*x ≤ c) :
    gammaMeasure a r S ≤ ENNReal.ofReal (exp c) := by
  let _ : IsProbabilityMeasure (gammaMeasure a t) := isProbabilityMeasure_gammaMeasure ha ht
  have hs : gammaMeasure a r S ≤ ENNReal.ofReal (exp c) * gammaMeasure a t S := by
    rw [gammaMeasure, gammaMeasure, withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul _ (show Measurable (gammaPDF a t) from
          (measurable_gammaPDFReal _ _).ennreal_ofReal)]
    apply setLIntegral_mono' hS
    intro x hx
    rcases le_or_gt 0 x with hp | hn
    · rw [gamma_density_tilt hr ht hp]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h x hx hp))) bot_le
    · simp [gammaPDF_of_neg hn]
  have hp : gammaMeasure a t S ≤ 1 := prob_le_one
  calc
    gammaMeasure a r S ≤ _ := hs
    _ ≤ ENNReal.ofReal (exp c) * 1 := mul_le_mul_of_nonneg_left hp bot_le
    _ = _ := mul_one _

/-- Both finite gamma tails at x = (a/r)y, for dimensionless threshold y.
The exponent is a(1+log y-y). Choosing a=k/2,r=n/2 gives the
coordinate lower-tail bound in G.2 and Eq. (22) for the full chi-square. -/
theorem gamma_chernoff {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 0 < y) :
    (y ≤ 1 → gammaMeasure a r (Iic (a/r*y)) ≤ ENNReal.ofReal (exp (a*(1+log y-y)))) ∧
    (1 ≤ y → gammaMeasure a r (Ici (a/r*y)) ≤ ENNReal.ofReal (exp (a*(1+log y-y)))) := by
  let t := r/y
  have ht : 0 < t := div_pos hr hy
  have heq : a*log (r/t) + (t-r)*(a/r*y) = a*(1+log y-y) := by
    have hrt : r/t = y := by dsimp [t]; field_simp [hr.ne', hy.ne']
    rw [hrt]
    dsimp [t]
    field_simp [hr.ne', hy.ne']
    ring
  constructor
  · intro h
    apply gamma_event_upper (t := t) ha hr ht measurableSet_Iic
    intro x hx _
    rw [← heq]
    have htr : r ≤ t := (le_div_iff₀ hy).mpr (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h)])
    exact add_le_add_right (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr htr)) _
  · intro h
    apply gamma_event_upper (t := t) ha hr ht measurableSet_Ici
    intro x hx _
    rw [← heq]
    have htr : t ≤ r := (div_le_iff₀ hy).mpr (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h)])
    exact add_le_add_right (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr htr)) _


/-- A gamma law with growing shape and fixed mean concentrates in each
fixed interior interval. A constant lower mass suffices for the speed-n
probability estimate. -/
theorem tilted_interval_mass {a : ℕ → ℝ} {z δ : ℝ} (hz : 0 < z)
    (hδ : 0 < δ) (hsmall : δ < z) (ha : Tendsto a atTop atTop) :
    ∀ᶠ n in atTop, ENNReal.ofReal (1/2) ≤
      gammaMeasure (a n) (a n/z) (Icc (z-δ) (z+δ)) := by
  let l := 1-δ/z
  let u := 1+δ/z
  have hd0 := div_pos hδ hz
  have hd1 := (div_lt_one hz).mpr hsmall
  have hl : 0 < l := sub_pos.mpr hd1
  have hl1 : l < 1 := by dsimp [l]; linarith
  have hu1 : 1 < u := by dsimp [u]; linarith
  have hu := zero_lt_one.trans hu1
  have hevent (y : ℝ) (hy : 0 < y) (hy1 : y ≠ 1) :
      ∀ᶠ n in atTop, exp (a n*(1+log y-y)) < 1/4 := by
    have hneg : 1+log y-y < 0 := by linarith [Real.log_lt_sub_one_of_pos hy hy1]
    exact (tendsto_exp_atBot.comp (ha.atTop_mul_const_of_neg hneg)).eventually_lt_const (by norm_num)
  filter_upwards [hevent l hl hl1.ne, hevent u hu hu1.ne', ha.eventually_gt_atTop 0] with n hL hU han
  let μ := gammaMeasure (a n) (a n/z)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure han (div_pos han hz)
  have hmean : a n/(a n/z) = z := by field_simp [han.ne', hz.ne']
  have hlo := (gamma_chernoff han (div_pos han hz) hl).1 hl1.le
  have hup := (gamma_chernoff han (div_pos han hz) hu).2 hu1.le
  have hel : a n/(a n/z)*l = z-δ := by rw [hmean]; dsimp [l]; field_simp [hz.ne']
  have heu : a n/(a n/z)*u = z+δ := by rw [hmean]; dsimp [u]; field_simp [hz.ne']
  rw [hel] at hlo
  rw [heu] at hup
  have hsub : (Icc (z-δ) (z+δ))ᶜ ⊆ Iic (z-δ) ∪ Ici (z+δ) := by
    intro x hx
    change ¬ (z-δ ≤ x ∧ x ≤ z+δ) at hx
    by_cases h : z-δ ≤ x
    · exact Or.inr (le_of_not_ge (fun h' => hx ⟨h,h'⟩))
    · exact Or.inl (le_of_not_ge h)
  have htail := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
  have hhalf : μ (Icc (z-δ) (z+δ))ᶜ ≤ ENNReal.ofReal (1/2) := by
    apply htail.trans
    apply (add_le_add (hlo.trans (ENNReal.ofReal_le_ofReal hL.le))
      (hup.trans (ENNReal.ofReal_le_ofReal hU.le))).trans
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsum := prob_add_prob_compl (μ := μ) (measurableSet_Icc (a := z-δ) (b := z+δ))
  have hprob := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hprob
  have hhalfR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhalf
  rw [ENNReal.toReal_ofReal (by norm_num)] at hhalfR
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Icc (z-δ) (z+δ)))]
  exact ENNReal.ofReal_le_ofReal (by linarith)


/-- The open-set half of G.2 in exponential-neighborhood form. For every
positive point z in O and every c > L(z), its probability is eventually
at least exp(-n c). Quantifying over z and c gives the usual lower bound,
including nonempty open sets that meet the positive orthant. -/
theorem open_lower {ι : Type*} [Fintype ι] {q : ℕ → ι → ℝ} {θ z : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hz : ∀ i, 0 < z i) {O : Set (ι → ℝ)} (hO : IsOpen O) (hzO : z ∈ O)
    {c : ℝ} (hc : gaussianRate θ z < c) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (exp (-(n:ℝ)*c)) ≤
      blockLaw n (q n) (fun _ => (n:ℝ)/2) O := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO z hzO
  let c' := (c + gaussianRate θ z)/2
  have hcc : c' < c := by dsimp [c']; linarith
  let cost := fun (p : ι → ℝ) (δ : ℝ) => gaussianRate p z + δ/2 * ∑ i, |p i / z i - 1|
  have hnear : ∀ᶠ δ in 𝓝[>] (0:ℝ), cost θ δ < c' := by
    have hct : ContinuousAt (cost θ) 0 := by dsimp [cost]; fun_prop
    apply (hct.eventually_lt continuousAt_const (by dsimp [cost,c']; linarith)).filter_mono
    exact nhdsWithin_le_nhds
  have hzi : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ∈ Ioo 0 (z i) := eventually_all.mpr (fun i => Ioo_mem_nhdsGT (hz i))
  have hdr : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  obtain ⟨δ, hδ, hδz, hδc⟩ := (hdr.and (hzi.and hnear)).exists
  let S := fun i => Icc (z i-δ) (z i+δ)
  let B := univ.pi S
  have hsub : B ⊆ O := by
    intro x hx
    apply hball
    apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq]
    have hxi := hx i (mem_univ i)
    change z i - δ ≤ x i ∧ x i ≤ z i + δ at hxi
    exact (abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩).trans_lt hδ.2
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n in atTop, ∀ i, 0 < q n i :=
    eventually_all.mpr (fun i => (hq i).eventually_const_lt (hθ i))
  have hm : ∀ᶠ n : ℕ in atTop, ∀ i, ENNReal.ofReal (1/2) ≤
      gammaMeasure ((n:ℝ)*q n i/2) ((n:ℝ)*q n i/(2*z i)) (S i) := by
    apply eventually_all.mpr
    intro i
    have ha : Tendsto (fun n : ℕ => (n:ℝ)*q n i/2) atTop atTop := by
      simpa only [div_eq_mul_inv] using
        (hcast.atTop_mul_pos (hθ i) (hq i)).atTop_mul_const (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    simpa only [div_div] using tilted_interval_mass (z := z i) (δ := δ) (hz i) hδ.1 (hδz i).2 ha
  have hcost : Tendsto (fun n => cost (q n) δ) atTop (𝓝 (cost θ δ)) := by
    unfold cost gaussianRate
    apply Tendsto.add
    · apply Tendsto.div_const
      apply tendsto_finsetSum
      intro i _
      exact ((tendsto_const_nhds.sub (hq i)).sub
        ((hq i).mul ((tendsto_const_nhds.div (hq i) (hθ i).ne').log (div_pos (hz i) (hθ i)).ne')))
    · apply tendsto_const_nhds.mul
      apply tendsto_finsetSum
      intro i _
      exact (((hq i).div_const (z i)).sub tendsto_const_nhds).abs
  let C := (1/2:ℝ)^(Fintype.card ι)
  have hC : 0 < C := by dsimp [C]; positivity
  have herr : ∀ᶠ n : ℕ in atTop, exp ((n:ℝ)*(c'-c)) < C :=
    (tendsto_exp_atBot.comp (hcast.atTop_mul_const_of_neg (sub_neg.mpr hcc))).eventually_lt_const hC
  filter_upwards [hm, hp, hcost.eventually_lt_const hδc, herr,
    hcast.eventually_gt_atTop 0] with n hmass hpn hcn hen hn
  let t := fun i => (n:ℝ)*q n i/(2*z i)
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure ((n:ℝ)*q n i/2) (t i)) :=
    fun i => isProbabilityMeasure_gammaMeasure (div_pos (mul_pos hn (hpn i)) (by norm_num))
      (div_pos (mul_pos hn (hpn i)) (mul_pos (by norm_num) (hz i)))
  have ht : ENNReal.ofReal C ≤ blockLaw n (q n) t B := by
    unfold blockLaw B
    rw [Measure.pi_pi, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => hmass i)
  have hscale : exp (-(n:ℝ)*c) ≤ exp (-(n:ℝ)*cost (q n) δ) * C := by
    rw [show -(n:ℝ)*c = -(n:ℝ)*c' + (n:ℝ)*(c'-c) by ring, Real.exp_add]
    exact mul_le_mul (exp_le_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left hcn hn]))
      hen.le (exp_pos _).le (exp_pos _).le
  calc
    _ ≤ _ := ENNReal.ofReal_le_ofReal hscale
    _ ≤ ENNReal.ofReal (exp (-(n:ℝ)*cost (q n) δ)) * blockLaw n (q n) t B := by
      rw [ENNReal.ofReal_mul (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ht bot_le
    _ ≤ blockLaw n (q n) (fun _ => (n:ℝ)/2) B := block_box_lower hn hpn hz (fun i => (hδz i).2)
    _ ≤ _ := measure_mono hsub


/-- Log likelihood at a point for the product gamma law relative to a tilt
with means v, divided by width. -/
noncomputable def affineRate {ι : Type*} [Fintype ι] (q v x : ι → ℝ) : ℝ :=
  (∑ i, (q i * log (v i / q i) + (q i/v i-1)*x i))/2

theorem affine_at_center {ι : Type*} [Fintype ι] {q z : ι → ℝ} (hz : ∀ i, 0 < z i) :
    affineRate q z z = -gaussianRate q z := by
  unfold affineRate gaussianRate
  have hid i : q i*log (z i/q i) + (q i/z i-1)*z i =
      -(z i-q i-q i*log (z i/q i)) := by
    field_simp [(hz i).ne']
    ring
  simp only [hid, Finset.sum_neg_distrib, neg_div]

/-- Integrating the upper likelihood on a box yields the matching local
upper estimate even for boxes touching the boundary of the positive orthant. -/
theorem block_box_upper {ι : Type*} [Fintype ι] {n δ : ℝ} {q v x : ι → ℝ}
    (hn : 0 < n) (hq : ∀ i, 0 < q i) (hv : ∀ i, 0 < v i) :
    blockLaw n q (fun _ => n/2) (univ.pi fun i => Icc (x i-δ) (x i+δ)) ≤
    ENNReal.ofReal (exp (n*(affineRate q v x + δ/2 * ∑ i, |q i / v i - 1|))) := by
  let ℓ := fun i => (n/2)*(q i*log (v i/q i) + (q i/v i-1)*x i + |q i/v i-1| * δ)
  have ha i : 0 < n*q i/2 := div_pos (mul_pos hn (hq i)) (by norm_num)
  have hr : 0 < n/2 := by positivity
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (n*q i/2) (n/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) hr
  have hcmp i : gammaMeasure (n*q i/2) (n/2) (Icc (x i-δ) (x i+δ)) ≤ ENNReal.ofReal (exp (ℓ i)) := by
    apply gamma_event_upper (t := n*q i/(2*v i)) (ha i) hr (div_pos (mul_pos hn (hq i)) (mul_pos (by norm_num) (hv i))) measurableSet_Icc
    intro y hy _
    have hrt : (n/2)/(n*q i/(2*v i)) = v i / q i := by field_simp [hn.ne', (hq i).ne', (hv i).ne']
    rw [hrt]
    have ht : n*q i/(2*v i)-n/2 = (n/2)*(q i/v i-1) := by field_simp [(hv i).ne']
    rw [ht]
    have hab : |y-x i| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdev := le_abs_self ((q i/v i-1)*(y-x i))
    rw [abs_mul] at hdev
    have hlim := hdev.trans (mul_le_mul_of_nonneg_left hab (abs_nonneg _))
    dsimp [ℓ]
    nlinarith [mul_le_mul_of_nonneg_left hlim hn.le]
  have hsum : ∑ i, ℓ i = n*(affineRate q v x + δ/2 * ∑ i, |q i / v i - 1|) := by
    simp only [ℓ, affineRate, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  unfold blockLaw
  rw [Measure.pi_pi, ← hsum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le)]
  exact Finset.prod_le_prod (fun i _ => hcmp i)

/-- For a tilt with negative log likelihood at x, an entire neighborhood of
x has a uniform exponential upper probability bound. -/
theorem local_upper {ι : Type*} [Fintype ι] {q : ℕ → ι → ℝ} {θ x v : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hv : ∀ i, 0 < v i) {c : ℝ} (hc : affineRate θ v x < -c) :
    ∃ U ∈ 𝓝 x, ∀ᶠ n : ℕ in atTop, blockLaw n (q n) (fun _ => (n:ℝ)/2) U ≤
      ENNReal.ofReal (exp (-(n:ℝ)*c)) := by
  let cost := fun (p : ι → ℝ) (δ : ℝ) => affineRate p v x + δ/2 * ∑ i, |p i / v i - 1|
  have hcont : ContinuousAt (cost θ) 0 := by dsimp [cost]; fun_prop
  have hsmall := (hcont.eventually_lt continuousAt_const (by simpa [cost] using hc)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hδpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hcδ⟩ := (hδpos.and hsmall).exists
  let B := univ.pi (fun i => Icc (x i-δ) (x i+δ))
  refine ⟨B, ?_, ?_⟩
  · apply Filter.mem_of_superset (Metric.ball_mem_nhds x hδ)
    intro y hy i _
    have hid := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hy) i
    rw [Real.dist_eq, abs_lt] at hid
    exact ⟨by linarith [hid.1], by linarith [hid.2]⟩
  · have hcst : Tendsto (fun n => cost (q n) δ) atTop (𝓝 (cost θ δ)) := by
      unfold cost affineRate
      apply Tendsto.add
      · apply Tendsto.div_const
        apply tendsto_finsetSum
        intro i _
        exact ((hq i).mul ((tendsto_const_nhds.div (hq i) (hθ i).ne').log
          (div_pos (hv i) (hθ i)).ne')).add ((((hq i).div_const _).sub tendsto_const_nhds).mul_const _)
      · apply tendsto_const_nhds.mul
        apply tendsto_finsetSum
        intro i _
        exact (((hq i).div_const _).sub tendsto_const_nhds).abs
    have hp : ∀ᶠ n in atTop, ∀ i, 0 < q n i :=
      eventually_all.mpr (fun i => (hq i).eventually_const_lt (hθ i))
    filter_upwards [hcst.eventually_lt_const hcδ, hp, eventually_gt_atTop (0:ℕ)] with n hn hpn hn0
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
    apply (block_box_upper (x := x) (δ := δ) hn' hpn hv).trans
    apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr _)
    change (n:ℝ)*cost (q n) δ ≤ -(n:ℝ)*c
    nlinarith [mul_lt_mul_of_pos_left hn hn']


/-- A nonpositive coordinate can be separated at any finite exponential
rate. Making just one tilt mean small suffices. -/
theorem boundary_tilt {ι : Type*} [Fintype ι] {θ x : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (i : ι) (hi : x i ≤ 0) (c : ℝ) :
    ∃ v : ι → ℝ, (∀ j, 0 < v j) ∧ affineRate θ v x < -c := by
  classical
  let M := max c 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right c 0]
  have hMc : c < M := by dsimp [M]; linarith [le_max_left c 0]
  let v := fun j => if j=i then θ i * exp (-2*M/θ i) else θ j
  have hv j : 0 < v j := by
    dsimp [v]
    split
    · exact mul_pos (hθ i) (Real.exp_pos _)
    · exact hθ j
  refine ⟨v, hv, ?_⟩
  have hsum : (∑ j, (θ j*log (v j/θ j) + (θ j/v j-1)*x j)) =
      θ i*log (v i/θ i) + (θ i/v i-1)*x i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [v, hj, (hθ j).ne']
    · simp
  unfold affineRate
  rw [hsum]
  have hi' : v i / θ i = exp (-2*M/θ i) := by simp [v, (hθ i).ne']
  rw [hi', Real.log_exp]
  have he : θ i * (-2*M/θ i) = -2*M := by field_simp [(hθ i).ne']
  rw [he]
  have hvle : v i ≤ θ i := by
    have hle : exp (-2*M/θ i) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (hθ i).le)
    simpa [v] using mul_le_mul_of_nonneg_left hle (hθ i).le
  have hnn := sub_nonneg.mpr ((one_le_div (hv i)).mpr hvle)
  linarith [mul_nonpos_of_nonneg_of_nonpos hnn hi]

/-- Absorb the cardinality of a fixed finite cover into any positive
exponent slack. -/
theorem finite_prefactor {c d : ℝ} (hcd : c < d) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, (N:ℝ≥0∞)*ENNReal.ofReal (exp (-(n:ℝ)*d)) ≤
      ENNReal.ofReal (exp (-(n:ℝ)*c)) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hM : 0 < (N:ℝ)+1 := by positivity
  have herr := (tendsto_exp_atBot.comp
    (hcast.atTop_mul_const_of_neg (sub_neg.mpr hcd))).eventually_lt_const (one_div_pos.mpr hM)
  filter_upwards [herr] with n hn
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ N)]
  apply ENNReal.ofReal_le_ofReal
  change exp ((n:ℝ)*(c-d)) < 1/((N:ℝ)+1) at hn
  have hmul := (lt_div_iff₀ hM).mp hn
  have he : exp (-(n:ℝ)*d) = exp (-(n:ℝ)*c) * exp ((n:ℝ)*(c-d)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right
    (show (N:ℝ)*exp ((n:ℝ)*(c-d)) ≤ 1 by nlinarith [exp_pos ((n:ℝ)*(c-d))])
    (exp_pos (-(n:ℝ)*c)).le]

/-- Compact-set upper half of the gamma-product LDP, including sets
meeting the boundary of the orthant. `d` is any lower bound on the rate
at positive members of F and `c<d` is the desired exponential bound. -/
theorem compact_upper {ι : Type*} [Fintype ι] {q : ℕ → ι → ℝ} {θ : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    {F : Set (ι → ℝ)} (hF : IsCompact F) {c d : ℝ} (hcd : c < d)
    (hfloor : ∀ x ∈ F, (∀ i, 0 < x i) → d ≤ gaussianRate θ x) :
    ∀ᶠ n : ℕ in atTop, blockLaw n (q n) (fun _ => (n:ℝ)/2) F ≤
      ENNReal.ofReal (exp (-(n:ℝ)*c)) := by
  classical
  let t := (c+d)/2
  have ht : c < t := by dsimp [t]; linarith
  have hd : t < d := by dsimp [t]; linarith
  have hw x (hx : x ∈ F) : ∃ v, (∀ i, 0 < v i) ∧ affineRate θ v x < -t := by
    by_cases hp : ∀ i, 0 < x i
    · refine ⟨x, hp, ?_⟩
      rw [affine_at_center hp]
      linarith [hfloor x hx hp]
    · push Not at hp
      obtain ⟨i, hi⟩ := hp
      exact boundary_tilt hθ i hi t
  have hlocal (x : F) : ∃ U ∈ 𝓝 (x : ι → ℝ), ∀ᶠ n : ℕ in atTop,
      blockLaw n (q n) (fun _ => (n:ℝ)/2) U ≤ ENNReal.ofReal (exp (-(n:ℝ)*t)) := by
    obtain ⟨v,hv,hl⟩ := hw x x.2
    exact local_upper hθ hq hv hl
  choose U hu hrate using hlocal
  have hb (x : F) : ∃ V, V ⊆ U x ∧ IsOpen V ∧ x.val ∈ V := mem_nhds_iff.mp (hu x)
  choose V hVU hVo hxV using hb
  obtain ⟨N, hcover⟩ := hF.elim_finite_subcover V hVo (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩)
  filter_upwards [N.eventually_all.mpr (fun i _ => hrate i), finite_prefactor ht N.card] with n hN hpre
  let μ := blockLaw n (q n) (fun _ => (n:ℝ)/2)
  calc
    μ F ≤ _ := measure_mono hcover
    _ ≤ ∑ i ∈ N, μ (V i) := measure_biUnion_finset_le _ _
    _ ≤ N.card • ENNReal.ofReal (exp (-(n:ℝ)*t)) :=
      N.sum_le_card_nsmul _ _ (fun i hi => (measure_mono (hVU i)).trans (hN i hi))
    _ ≤ _ := by simpa [nsmul_eq_mul] using hpre


/-- For closed F the bounded part is covered by finitely many local
probability estimates. For its unbounded part a second gamma tilt gives
an exponentially small probability outside a compact rectangle. This is
the closed-set half of G.2 in strict-exponent form. -/
theorem closed_upper {ι : Type*} [Fintype ι] {q : ℕ → ι → ℝ} {θ : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    {F : Set (ι → ℝ)} (hF : IsClosed F) {c d : ℝ} (hcd : c < d)
    (hfloor : ∀ x ∈ F, (∀ i, 0 < x i) → d ≤ gaussianRate θ x) :
    ∀ᶠ n : ℕ in atTop, blockLaw n (q n) (fun _ => (n:ℝ)/2) F ≤
      ENNReal.ofReal (exp (-(n:ℝ)*c)) := by
  classical
  let t := (c+d)/2
  have hct : c < t := by dsimp [t]; linarith
  have htd : t < d := by dsimp [t]; linarith
  let D := fun i => 4*(t + (θ i+1) * log 2 / 2)
  let K := Icc (0 : ι → ℝ) D
  let Bad (i : ι) : Set (ι → ℝ) := (fun x : ι → ℝ => x i) ⁻¹' (Icc 0 (D i))ᶜ
  have hsub : F ⊆ (F ∩ K) ∪ ⋃ i, Bad i := by
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl ⟨hx,h⟩
    · right
      by_contra hn
      apply h
      have hi i : x i ∈ Icc 0 (D i) := by
        by_contra hxi
        exact hn (mem_iUnion.mpr ⟨i, hxi⟩)
      exact ⟨fun i => (hi i).1, fun i => (hi i).2⟩
  have hcut := compact_upper hθ hq (isCompact_Icc.inter_left hF) htd
    (F := F ∩ K) (fun x hx => hfloor x hx.1)
  have hqb : ∀ᶠ n in atTop, ∀ i, 0 < q n i ∧ q n i < θ i+1 :=
    eventually_all.mpr (fun i => ((hq i).eventually_const_lt (hθ i)).and
      ((hq i).eventually_lt_const (by linarith : θ i < θ i+1)))
  filter_upwards [hcut, hqb, eventually_gt_atTop (0:ℕ), finite_prefactor hct (Fintype.card ι+1)]
    with n hb hqi hn hpref
  let m := (n:ℝ)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hn
  let μi := fun i => gammaMeasure (m*q n i/2) (m/2)
  let μ := Measure.pi μi
  have ha i : 0 < m*q n i/2 := div_pos (mul_pos hm (hqi i).1) (by norm_num)
  have hr : 0 < m/2 := by positivity
  let _ : ∀ i, IsProbabilityMeasure (μi i) := fun i => isProbabilityMeasure_gammaMeasure (ha i) hr
  let p := ENNReal.ofReal (exp (-m*t))
  have htail i : μ (Bad i) ≤ p := by
    change Measure.pi μi (Function.eval i ⁻¹' (Icc 0 (D i))ᶜ) ≤ p
    rw [(measurePreserving_eval μi i).measure_preimage measurableSet_Icc.compl.nullMeasurableSet]
    apply gamma_event_upper (t := m/4) (ha i) hr (by positivity) measurableSet_Icc.compl
    intro y hy hy0
    have hbig : D i < y := lt_of_not_ge (fun h => hy ⟨hy0,h⟩)
    have heq : (m/2)/(m/4) = 2 := by field_simp [hm.ne']; ring
    rw [heq]
    have ha' := mul_le_mul_of_nonneg_right (hqi i).2.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have hh : q n i * log 2/2 - y/4 ≤ -t := by dsimp [D] at hbig; linarith
    nlinarith [mul_le_mul_of_nonneg_left hh hm.le]
  have hun : μ (⋃ i, Bad i) ≤ (Fintype.card ι:ℝ≥0∞)*p := by
    apply (measure_iUnion_fintype_le μ Bad).trans
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => htail i)
  have hμ : μ (F ∩ K) ≤ p := hb
  calc
    μ F ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ p + (Fintype.card ι:ℝ≥0∞)*p := add_le_add hμ hun
    _ = (↑(Fintype.card ι+1):ℝ≥0∞)*p := by rw [Nat.cast_add_one, add_mul, one_mul, add_comm]
    _ ≤ _ := hpref


/-- Gaussian energy rate, infinite outside the open positive orthant. -/
noncomputable def extendedRate {ι : Type*} [Fintype ι] (θ z : ι → ℝ) : EReal :=
  if ∀ i, 0 < z i then (gaussianRate θ z : EReal) else ⊤

/-- Normalized extended-real log probability, including zero-probability events. -/
noncomputable def normalizedLog (n : ℕ) (p : ℝ≥0∞) : EReal :=
  (((n:ℝ)⁻¹:ℝ) : EReal) * ENNReal.log p

theorem normalizedLog_mono (n : ℕ) : Monotone (normalizedLog n) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hab) (EReal.coe_nonneg.mpr (by positivity))

theorem normalizedLog_exp {n : ℕ} (hn : 0 < n) (c : ℝ) :
    normalizedLog n (ENNReal.ofReal (exp (-(n:ℝ)*c))) = ((-c:ℝ):EReal) := by
  unfold normalizedLog
  rw [ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp, ← EReal.coe_mul]
  congr 1
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [h]

/-- Lemma G.2: the speed-n large-deviation principle and compact finite
sublevels for independent scaled chi-square coordinates, represented by
their product gamma law with shapes k_{i,n}/2 and common rate n/2.
At zero width the definition of normalizedLog is immaterial for both limits. -/
theorem gaussian_block_ldp {ι : Type*} [Fintype ι] {q : ℕ → ι → ℝ} {θ : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i))) :
    let μ := fun n : ℕ => blockLaw n (q n) (fun _ => (n:ℝ)/2)
    (∀ O, IsOpen O → -(⨅ z : O, extendedRate θ z) ≤
      liminf (fun n => normalizedLog n (μ n O)) atTop) ∧
    (∀ F, IsClosed F → limsup (fun n => normalizedLog n (μ n F)) atTop ≤
      -(⨅ z : F, extendedRate θ z)) ∧
    ∀ b : ℝ, IsCompact {z | extendedRate θ z ≤ b} := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro O hO
    let G := fun n : ℕ => normalizedLog n (blockLaw n (q n) (fun _ => (n:ℝ)/2) O)
    let I := ⨅ z : O, extendedRate θ z
    change -I ≤ liminf G atTop
    by_contra! hn
    have hneg : I < -liminf G atTop := by simpa using (EReal.neg_lt_neg_iff.mpr hn)
    obtain ⟨c, hcI, hcG⟩ := EReal.exists_between_coe_real hneg
    obtain ⟨z, hzc⟩ := iInf_lt_iff.mp hcI
    have hz : ∀ i, 0 < z.val i := by
      by_contra hp
      simp [extendedRate, hp] at hzc
    have hrate : gaussianRate θ z.val < c := EReal.coe_lt_coe_iff.mp (by simpa [extendedRate,hz] using hzc)
    have hl : ((-c : ℝ):EReal) ≤ liminf G atTop := by
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [open_lower hθ hq hz hO z.2 hrate, eventually_gt_atTop (0:ℕ)] with n hp hnp
      rw [← normalizedLog_exp hnp c]
      exact normalizedLog_mono n hp
    have hlt : liminf G atTop < ((-c:ℝ):EReal) := by simpa using (EReal.neg_lt_neg_iff.mpr hcG)
    exact (not_lt_of_ge hl) hlt
  · intro F hF
    let G := fun n : ℕ => normalizedLog n (blockLaw n (q n) (fun _ => (n:ℝ)/2) F)
    let I := ⨅ z : F, extendedRate θ z
    change limsup G atTop ≤ -I
    by_contra! hn
    have hneg : -limsup G atTop < I := by simpa using (EReal.neg_lt_neg_iff.mpr hn)
    obtain ⟨c, hcG, hcI⟩ := EReal.exists_between_coe_real hneg
    obtain ⟨d, hcd, hdI⟩ := EReal.exists_between_coe_real hcI
    have hfloor z (hz : z ∈ F) (hp : ∀ i, 0 < z i) : d ≤ gaussianRate θ z := by
      have hh : I ≤ extendedRate θ z := iInf_le _ (⟨z,hz⟩ : F)
      exact EReal.coe_le_coe_iff.mp (by simpa [extendedRate,hp] using (hdI.le.trans hh))
    have hl : limsup G atTop ≤ ((-c:ℝ):EReal) := by
      apply limsup_le_of_le (by isBoundedDefault)
      filter_upwards [closed_upper hθ hq hF (EReal.coe_lt_coe_iff.mp hcd) hfloor,
        eventually_gt_atTop (0:ℕ)] with n hp hnp
      rw [← normalizedLog_exp hnp c]
      exact normalizedLog_mono n hp
    have hlt : ((-c:ℝ):EReal) < limsup G atTop := by simpa using (EReal.neg_lt_neg_iff.mpr hcG)
    exact (not_lt_of_ge hl) hlt
  · intro b
    have heq : {z | extendedRate θ z ≤ b} = gaussianSet θ b := by
      ext z
      by_cases hp : ∀ i, 0 < z i <;> simp [extendedRate, gaussianSet, hp]
    rw [heq]
    exact gaussianSet_compact hθ


/-- Jacobian identity for rescaling an actual gamma density. Valid at zero
as well as for positive or negative arguments. -/
theorem gamma_density_scale {a r m : ℝ} (hr : 0 < r) (hm : 0 < m) (x : ℝ) :
    gammaPDF a r x = ENNReal.ofReal m⁻¹ * gammaPDF a (r*m) (m⁻¹*x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg (mul_nonneg (inv_pos.mpr hm).le hx),
      ← ENNReal.ofReal_mul (inv_pos.mpr hm).le]
    congr 1
    rw [Real.mul_rpow hr.le hm.le, Real.mul_rpow (inv_pos.mpr hm).le hx,
      Real.inv_rpow hm.le, Real.rpow_sub hm a 1, Real.rpow_one]
    have harg : r*m*(m⁻¹*x) = r*x := by field_simp [hm.ne']
    rw [harg]
    have hp := (Real.rpow_pos_of_pos hm a).ne'
    field_simp [hm.ne', hp]
  · rw [gammaPDF_of_neg hx, gammaPDF_of_neg (mul_neg_of_pos_of_neg (inv_pos.mpr hm) hx), mul_zero]

/-- Dividing a gamma variable by a positive width multiplies its rate by
that width. The proof changes variables in the restricted Lebesgue integral. -/
theorem gamma_map_scale {a r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    Measure.map (fun x => m⁻¹*x) (gammaMeasure a r) = gammaMeasure a (r*m) := by
  apply Measure.ext
  intro S hS
  let f := fun x : ℝ => m⁻¹*x
  have hf : Measurable f := measurable_const_mul _
  have hg : Measurable (gammaPDF a (r*m)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have he : gammaPDF a r = fun x => ENNReal.ofReal m⁻¹ * gammaPDF a (r*m) (f x) :=
    funext (gamma_density_scale hr hm)
  rw [Measure.map_apply hf hS]
  change gammaMeasure a r (f ⁻¹' S) = _
  have hgf : Measurable (fun x => gammaPDF a (r*m) (f x)) := hg.comp hf
  rw [gammaMeasure, withDensity_apply _ (hf hS), he, lintegral_const_mul _ hgf,
    ← setLIntegral_map hS hg hf]
  change ENNReal.ofReal m⁻¹ * (∫⁻ y in S, gammaPDF a (r*m) y ∂Measure.map (fun x => m⁻¹*x) volume) = _
  rw [Real.map_volume_mul_left (inv_ne_zero hm.ne'), inv_inv, abs_of_pos hm,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.mpr hm).le, inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one, one_mul,
    gammaMeasure, withDensity_apply _ hS]

/-- Given independent variables m Z_i with chi-square laws of integer
degrees k_i (gamma shape k_i/2 and rate 1/2), the joint law of Z is the
gamma product used by the LDP. The measurable space may depend on width
in the subsequent theorem. -/
theorem law_of_independent_chiSquare {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ι → Ω → ℝ} {k : ι → ℕ} {m : ℝ} (hm : 0 < m)
    (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun i w => m * Z i w) P)
    (hLaw : ∀ i, Measure.map (fun w => m*Z i w) P = gammaMeasure ((k i:ℝ)/2) (1/2)) :
    Measure.map (fun w i => Z i w) P = blockLaw m (fun i => (k i:ℝ)/m) (fun _ => m/2) := by
  let f := fun x : ℝ => m⁻¹*x
  have hf : Measurable f := measurable_const_mul _
  have he (i : ι) : f ∘ (fun w => m * Z i w) = Z i := by
    funext w
    dsimp [f]
    field_simp [hm.ne']
  have hindZ : iIndepFun Z P := by
    simpa only [he] using hind.comp (fun _ => f) (fun _ => hf)
  rw [iIndepFun.map_fun_eq_pi_map (fun i => (hZ i).aemeasurable) hindZ]
  unfold blockLaw
  congr 1
  funext i
  have hmeas : Measurable (fun w => m*Z i w) := measurable_const.mul (hZ i)
  rw [← he i, ← Measure.map_map hf hmeas, hLaw i]
  change Measure.map (fun x => m⁻¹*x) _ = _
  rw [gamma_map_scale (by norm_num : (0:ℝ)<1/2) hm]
  congr 1 <;> field_simp [hm.ne']

/-- Original degrees-of-freedom formulation of Lemma G.2. Probability laws
and independence are required only eventually, since the conclusions are
limits in width. The width normalization also implies the limiting
dimension fractions sum to one. -/
theorem independent_chiSquare_block_ldp {ι : Type*} [Fintype ι] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, ι → Ω n → ℝ) (k : ℕ → ι → ℕ) {θ : ι → ℝ}
    (hZ : ∀ n i, Measurable (Z n i)) (hθ : ∀ i, 0 < θ i)
    (hsum : ∀ n, ∑ i, k n i = n)
    (hfrac : ∀ i, Tendsto (fun n => (k n i:ℝ)/(n:ℝ)) atTop (𝓝 (θ i)))
    (hind : ∀ᶠ n : ℕ in atTop, iIndepFun (fun i w => (n:ℝ)*Z n i w) (P n))
    (hLaw : ∀ᶠ n : ℕ in atTop, ∀ i, Measure.map (fun w => (n:ℝ)*Z n i w) (P n) =
      gammaMeasure ((k n i:ℝ)/2) (1/2)) :
    let μ := fun n => Measure.map (fun w i => Z n i w) (P n)
    (∑ i, θ i = 1) ∧
    (∀ O, IsOpen O → -(⨅ z : O, extendedRate θ z) ≤
      liminf (fun n => normalizedLog n (μ n O)) atTop) ∧
    (∀ F, IsClosed F → limsup (fun n => normalizedLog n (μ n F)) atTop ≤
      -(⨅ z : F, extendedRate θ z)) ∧
    ∀ b : ℝ, IsCompact {z | extendedRate θ z ≤ b} := by
  let q := fun (n : ℕ) i => (k n i:ℝ)/(n:ℝ)
  have he : ∀ᶠ n : ℕ in atTop, Measure.map (fun w i => Z n i w) (P n) =
      blockLaw n (q n) (fun _ => (n:ℝ)/2) := by
    filter_upwards [hind, hLaw, eventually_gt_atTop (0:ℕ)] with n hi hl hn
    apply law_of_independent_chiSquare (by exact_mod_cast hn) (hZ n) hi hl
  have hlim : Tendsto (fun n => ∑ i, q n i) atTop (𝓝 (∑ i, θ i)) :=
    tendsto_finsetSum _ (fun i _ => hfrac i)
  have hone : ∀ᶠ n : ℕ in atTop, (∑ i, q n i) = 1 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hs : (∑ i, (k n i:ℝ)) = n := by exact_mod_cast hsum n
    simp only [q, div_eq_mul_inv, ← Finset.sum_mul, hs]
    exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')
  obtain ⟨hl, hu, hcomp⟩ := gaussian_block_ldp hθ hfrac
  refine ⟨tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hone.mono (fun _ hh => hh.symm))), ?_, ?_, hcomp⟩
  · intro O ho
    rw [liminf_congr (he.mono (fun n hn => congrArg (fun μ : Measure (ι → ℝ) => normalizedLog n (μ O)) hn))]
    exact hl O ho
  · intro F hf
    rw [limsup_congr (he.mono (fun n hn => congrArg (fun μ : Measure (ι → ℝ) => normalizedLog n (μ F)) hn))]
    exact hu F hf

end MuonOutlier.BlockProbability
