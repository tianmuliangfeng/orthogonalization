import MuonOutlier.AngularProbability
import MuonOutlier.GaussianOptimum

/-! The finite-width angular block objective of Theorem E.1. -/
namespace MuonOutlier.AngularOptimum
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open MuonOutlier.BlockDual MuonOutlier.BlockProbability MuonOutlier.AngularProbability
open MuonOutlier.GaussianRecovery
variable {ι : Type*} [Fintype ι]

noncomputable def law (q : ℕ → ι → ℝ) (n : ℕ) : Measure (ι → ℝ) :=
  (blockLaw n (q n) (fun _ => (n:ℝ)/2)).map proportions

theorem typical {θ : ι → ℝ} {q : ℕ → ι → ℝ} (hθ : ∀ i, 0 < θ i) (hs : total θ = 1)
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    {V : Set (ι → ℝ)} (hV : IsOpen V) (htV : θ ∈ V) :
    ∀ᶠ n in atTop, ENNReal.ofReal (1/2) ≤ law q n V := by
  have he : proportions θ = θ := by ext i; simp [proportions,hs]
  have h := GaussianNear.typical_event_mass hθ hq (open_lift hV) ⟨hs ▸ one_ne_zero, by simpa only [he] using htV⟩
  filter_upwards [h] with n hn
  rw [law, Measure.map_apply measurable_proportions hV.measurableSet]
  exact hn.trans (measure_mono (fun _ hz => hz.2))

theorem local_lower {θ z : ι → ℝ} {q : ℕ → ι → ℝ} (hθ : ∀ i, 0 < θ i)
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i))) (hz : ∀ i, 0 < z i) (hzs : total z = 1)
    {V : Set (ι → ℝ)} (hV : IsOpen V) (hzV : z ∈ V) {c : ℝ} (hc : gaussianRate θ z < c) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (exp (-(n:ℝ)*c)) ≤ law q n V := by
  have he : proportions z = z := by ext i; simp [proportions,hzs]
  have h := open_lower hθ hq hz (open_lift hV) ⟨hzs ▸ one_ne_zero, by simpa only [he] using hzV⟩ hc
  filter_upwards [h] with n hn
  rw [law,Measure.map_apply measurable_proportions hV.measurableSet]
  exact hn.trans (measure_mono (fun _ h => h.2))

theorem probability_box {θ : ι → ℝ} {q : ℕ → ι → ℝ} (hθ : ∀ i, 0 < θ i)
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i))) :
    ∀ᶠ n in atTop, IsProbabilityMeasure (law q n) ∧ ∀ᵐ z ∂law q n, ∀ i, z i ≤ 1 := by
  have hqpos := eventually_all.mpr (fun i => (hq i).eventually_const_lt (hθ i))
  filter_upwards [hqpos,eventually_gt_atTop (0:ℕ)] with n hnq hn0
  have hn : 0 < (n:ℝ) := by exact_mod_cast hn0
  let γ := fun i => gammaMeasure ((n:ℝ)*q n i/2) ((n:ℝ)/2)
  let : ∀ i, IsProbabilityMeasure (γ i) := fun i => isProbabilityMeasure_gammaMeasure
    (div_pos (mul_pos hn (hnq i)) (by norm_num)) (div_pos hn (by norm_num))
  change IsProbabilityMeasure ((Measure.pi γ).map proportions) ∧ _
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_proportions.aemeasurable).mpr inferInstance,?_⟩
  have hnn (i : ι) : ∀ᵐ t ∂γ i, 0 ≤ t := by
    rw [ae_iff]
    simp only [not_le]
    change gammaMeasure _ _ (Iio 0) = 0
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hzpos : ∀ᵐ z ∂Measure.pi γ, ∀ i, 0 ≤ z i := by
    apply ae_all_iff.mpr
    intro i
    have h := hnn i
    rw [← (measurePreserving_eval γ i).map_eq] at h
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ici).mp h
  have hmeas : MeasurableSet {z : ι → ℝ | ∀ i, z i ≤ 1} := by
    have he : {z : ι → ℝ | ∀ i, z i ≤ 1} = ⋂ i, {z : ι → ℝ | z i ≤ 1} := by ext; simp
    rw [he]; exact MeasurableSet.iInter (fun i => measurableSet_le (measurable_pi_apply i) measurable_const)
  apply (ae_map_iff measurable_proportions.aemeasurable hmeas).mpr
  filter_upwards [hzpos] with z hz i
  by_cases ht : total z = 0
  · simp [proportions,ht]
  · have hpos := lt_of_le_of_ne (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hz i)) (Ne.symm ht)
    exact (div_le_one hpos).mpr (Finset.single_le_sum (s := Finset.univ) (fun j _ => hz j) (Finset.mem_univ i))

theorem penalty_cap {p : ℝ} (hp : 0 ≤ p) (x : ι → ℝ) {z : ι → ℝ} (h : ∀ i, z i ≤ 1) :
    penalty p x z ≤ (sqrt (∑ i, x i^2))^p := by
  have he : energy z x ≤ ∑ i, x i^2 := Finset.sum_le_sum (fun i _ => by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (h i) (sq_nonneg (x i)))
  apply Real.rpow_le_rpow (le_max_left _ _) _ hp
  exact max_le (sqrt_nonneg _) (by linarith [sqrt_le_sqrt he])

noncomputable def scaledCost (p : ℝ) (q : ℕ → ι → ℝ) (B : ℕ → ℝ) (n : ℕ) (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (B n) * ∫⁻ z, ENNReal.ofReal (penalty p x z) ∂law q n

theorem eventually_cost_finite {θ : ι → ℝ} {q : ℕ → ι → ℝ} (p : ℝ) (B : ℕ → ℝ)
    (hp : 0 < p) (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i))) :
    ∀ᶠ n in atTop, ∀ x, scaledCost p q B n x ≠ ∞ := by
  filter_upwards [probability_box hθ hq] with n hn
  let := hn.1
  intro x
  have h := lintegral_mono_ae (hn.2.mono (fun _ hz => ENNReal.ofReal_le_ofReal (penalty_cap hp.le x hz)))
  rw [lintegral_const, measure_univ, mul_one] at h
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)).ne

theorem contracted_rate_gap [Nonempty ι] {θ y : ι → ℝ} {lam b : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : total θ = 1) (hy : Feasible (angularSet θ b) y) (hlam : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ d > b, ∀ z, (∀ i, 0 < z i) → (total z = 0 ∨ 1 ≤ energy (proportions z) (fun i => lam*y i)) → d ≤ gaussianRate θ z := by
  let F := {z : ι → ℝ | 1 ≤ energy z (fun i => lam*y i)}
  have hF : IsClosed F := by
    apply isClosed_le continuous_const
    unfold energy
    fun_prop
  have hbad' (z : ι → ℝ) (h : z ∈ angularSet θ b) : z ∉ F := by
    have he : energy z (fun i => lam*y i) = lam^2 * energy z y := by
      unfold energy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hu := mul_le_mul_of_nonneg_left (hy.2 z h) (sq_nonneg lam)
    have hv : lam^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hlam1) (by linarith : 0<1+lam)]
    intro hz
    change 1 ≤ energy z (fun i => lam*y i) at hz
    linarith
  let L := {z | total z = 0 ∨ proportions z ∈ F}
  have hbad (z : ι → ℝ) (hz : z ∈ gaussianSet θ b) : z ∉ L := by
    have ht : 0 < total z := Finset.sum_pos (fun i _ => hz.1 i) Finset.univ_nonempty
    have hu : ∀ i, 0 < proportions z i := fun i => div_pos (hz.1 i) ht
    have hnorm : total (proportions z) = 1 := by
      simp only [total,proportions,← Finset.sum_div]
      exact div_self ht.ne'
    have hc := rate_contraction hθ hs hz.1
    unfold simplexRate extendedRate at hc
    rw [ite_eq_left ⟨hu,hnorm⟩,ite_eq_left hz.1,EReal.coe_le_coe_iff] at hc
    exact fun ha => hbad' _ ⟨hu,hnorm,hc.trans hz.2⟩ (ha.resolve_left ht.ne')
  let K := gaussianSet θ (b+1) ∩ L
  have hk : IsCompact K := (gaussianSet_compact hθ).inter_right (closed_lift hF)
  have hcont : ContinuousOn (gaussianRate θ) K := by
    unfold gaussianRate
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro i _
    have hev := (continuous_apply (A := fun _ : ι => ℝ) i).continuousOn (s := K)
    exact (hev.sub continuousOn_const).sub (continuousOn_const.mul
      ((hev.div_const (θ i)).log (fun z hz => (div_pos (hz.1.1 i) (hθ i)).ne')))
  by_cases hne : K.Nonempty
  · obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn hne hcont
    have hcrit : b < gaussianRate θ z :=
      lt_of_not_ge (fun h => (hbad z ⟨hz.1.1,h⟩) hz.2)
    refine ⟨gaussianRate θ z,hcrit,?_⟩
    intro w hw hE
    by_cases hlow : gaussianRate θ w ≤ b+1
    · exact (isMinOn_iff.mp hm) w ⟨⟨hw,hlow⟩,hE⟩
    · exact hz.1.2.trans (le_of_not_ge hlow)
  · refine ⟨b+1, by linarith, ?_⟩
    intro z hz hE
    exact le_of_not_ge (fun hl => hne ⟨z, ⟨hz,hl⟩,hE⟩)


theorem contracted_penalty_vanishes [Nonempty ι] {q : ℕ → ι → ℝ}
    {θ y : ι → ℝ} {lam b p : ℝ} {B : ℕ → ℝ} (hθ : ∀ i, 0 < θ i) (hs : total θ = 1)
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hy : Feasible (angularSet θ b) y) (hlam : 0 ≤ lam) (hlam1 : lam < 1) (hp : 0 < p)
    (hB : ∀ᶠ n in atTop, 0 < B n) (hrate : Tendsto (fun n : ℕ => log (B n)/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n => scaledCost p q B n (fun i => lam*y i)) atTop (𝓝 0) := by
  classical
  let x := fun i => lam*y i
  let F := {z : ι → ℝ | 1 ≤ energy z x}
  have hF : IsClosed F := by apply isClosed_le continuous_const; unfold energy; fun_prop
  obtain ⟨d,hd,hfloor⟩ := contracted_rate_gap hθ hs hy hlam hlam1
  let t := (b+d)/2
  have ht : t < d := by dsimp [t]; linarith
  have hu := closed_upper hθ hq (closed_lift hF) ht (fun z hz hp => hfloor z hp hz)
  let C := (sqrt (∑ i, x i^2))^p
  apply budget_kills_exponent (C := C) hB hrate (show b < t by dsimp [t]; linarith)
  filter_upwards [hu,probability_box hθ hq] with n huu hn
  have hmass : law q n F ≤ ENNReal.ofReal (exp (-(n:ℝ)*t)) := by
    rw [law,Measure.map_apply measurable_proportions hF.measurableSet]
    exact (measure_mono (fun _ h => Or.inr h)).trans huu
  have hpt : ∀ᵐ z ∂law q n, ENNReal.ofReal (penalty p x z) ≤ F.indicator (fun _ => ENNReal.ofReal C) z := by
    filter_upwards [hn.2] with z hz
    by_cases h : z ∈ F
    · rw [indicator_of_mem h]; exact ENNReal.ofReal_le_ofReal (penalty_cap hp.le x hz)
    · have he : energy z x < 1 := lt_of_not_ge h
      simp [indicator_of_notMem h,penalty,max_eq_left (sub_nonpos.mpr (sqrt_le_one.mpr he.le)), Real.zero_rpow hp.ne']
  have hh := lintegral_mono_ae hpt
  rw [lintegral_indicator hF.measurableSet, setLIntegral_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hmass bot_le)


theorem active_point {θ x z : ι → ℝ} {b : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : total θ = 1) (hb : 0 < b) (hz : z ∈ angularSet θ b) (hv : 1 < energy z x) :
    ∃ w, (∀ i, 0 < w i) ∧ total w = 1 ∧ gaussianRate θ w < b ∧ 1 < energy w x := by
  rw [angularSet_eq_gaussian_slice hθ hs] at hz
  let mix (t : ℝ) := fun i => (1-t)*z i+t*θ i
  have he : ContinuousAt (fun t => energy (mix t) x) 0 := by dsimp [energy,mix]; fun_prop
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < energy (mix t) x :=
    (continuousAt_const.eventually_lt he (by simpa [mix] using hv)).filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hE⟩ := (hI.and hnear).exists
  refine ⟨mix t, fun i => add_pos (mul_pos (sub_pos.mpr ht.2) (hz.1.1 i)) (mul_pos ht.1 (hθ i)), ?_, ?_, hE⟩
  · change (∑ i, ((1-t)*z i+t*θ i)) = 1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hz.2,show ∑ i, θ i = 1 from hs]
    ring
  have hbd := GaussianNear.mix_rate_bound hθ hz.1.1 ht.1.le ht.2.le
  exact hbd.trans_lt (by nlinarith [mul_le_mul_of_nonneg_left hz.1.2 (sub_pos.mpr ht.2).le, mul_pos ht.1 hb])

theorem subsequential_feasibility {q : ℕ → ι → ℝ} {θ x : ι → ℝ}
    {xk : ℕ → (ι → ℝ)} {width : ℕ → ℕ} {B : ℕ → ℝ} {b p C : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : total θ = 1) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hw : Tendsto width atTop atTop) (hx : Tendsto xk atTop (𝓝 x))
    (hnn : ∀ᶠ k in atTop, ∀ i, 0 ≤ xk k i) (hp : 0 < p) (hb : 0 ≤ b)
    (hB : Tendsto B atTop atTop) (hrate : Tendsto (fun n : ℕ => log (B n)/(n:ℝ)) atTop (𝓝 b))
    (hcap : ∀ᶠ k in atTop, ENNReal.ofReal (B (width k)) *
      (∫⁻ z, ENNReal.ofReal (penalty p (xk k) z) ∂
        law q (width k)) ≤ ENNReal.ofReal C) :
    Feasible (angularSet θ b) x := by
  let μ := law q
  have hprob := (probability_box hθ hq).mono (fun _ hn => hn.1)
  have breach (w : ι → ℝ) (hv : 1 < energy w x)
      (hcost : ∀ V : Set (ι → ℝ), IsOpen V → w ∈ V →
        Tendsto (fun n => B n*((μ n) V).toReal) atTop atTop) : False := by
    obtain ⟨V,hV,hwV,a,ha,hact⟩ := GaussianNear.active_neighborhood hp hx hv
    have hbig := ((hcost V hV hwV).comp hw).const_mul_atTop ha
    have events := hact.and (hcap.and ((hw.eventually hprob).and (hw.eventually (hB.eventually_gt_atTop 0))))
    obtain ⟨k,⟨hactive,hc,hpr,hBp⟩,hh⟩ :=
      (events.and (hbig.eventually_gt_atTop (max C 0))).exists
    let _ : IsProbabilityMeasure (μ (width k)) := hpr
    let g := fun z => ENNReal.ofReal (penalty p (xk k) z)
    have hpt : V.indicator (fun _ => ENNReal.ofReal a) ≤ g := by
      intro z
      by_cases hz : z ∈ V
      · rw [indicator_of_mem hz]; exact ENNReal.ofReal_le_ofReal (hactive z hz)
      · simp [indicator_of_notMem hz]
    have hi := lintegral_mono (μ := μ (width k)) hpt
    rw [lintegral_indicator hV.measurableSet, setLIntegral_const] at hi
    have hbound := (mul_le_mul_of_nonneg_left hi (show 0 ≤ ENNReal.ofReal (B (width k)) from bot_le)).trans hc
    have hfin := measure_ne_top (μ (width k)) V
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hBp.le] at hbound
    have hvR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (mul_nonneg hBp.le (mul_nonneg ha.le ENNReal.toReal_nonneg)),
      ENNReal.toReal_ofReal'] at hvR
    change max C 0 < a * (B (width k)*((μ (width k)) V).toReal) at hh
    linarith only [hh,hvR,mul_left_comm a (B (width k)) (((μ (width k)) V).toReal)]
  refine ⟨fun i => ge_of_tendsto (((continuous_apply i).continuousAt.tendsto).comp hx)
      (hnn.mono (fun _ h => h i)), ?_⟩
  intro z hz
  by_contra! hv
  rcases hb.eq_or_lt with hzero | hposb
  · subst b
    rw [angularSet_eq_gaussian_slice hθ hs,gaussian_zero_budget hθ] at hz
    obtain rfl := mem_singleton_iff.mp hz.1
    apply breach _ hv
    intro V hV htV
    have hmass := typical hθ hs hq hV htV
    have hdiv := hB.atTop_mul_const (by norm_num : (0:ℝ)<1/2)
    apply tendsto_atTop_mono' atTop _ hdiv
    filter_upwards [hmass,hprob,hB.eventually_gt_atTop 0] with n hn hpr hBn
    let _ : IsProbabilityMeasure (μ n) := hpr
    have hr := ENNReal.toReal_mono (measure_ne_top (μ n) V) hn
    rw [ENNReal.toReal_ofReal (by norm_num)] at hr
    exact mul_le_mul_of_nonneg_left hr hBn.le
  · obtain ⟨w,hwpos,hws,hL,hwv⟩ := active_point hθ hs hposb hz hv
    apply breach w hwv
    intro V hV hwV
    let c := (gaussianRate θ w+b)/2
    have hlc : gaussianRate θ w < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    apply MuonOutlier.PenaltyLimits.budget_times_lower_tail (hB.eventually_gt_atTop 0) hrate hcb
    filter_upwards [local_lower hθ hq hwpos hws hV hwV hlc, hprob] with n hn hpr
    let _ : IsProbabilityMeasure (μ n) := hpr
    have hh := ENNReal.toReal_mono (measure_ne_top (μ n) V) hn
    rw [ENNReal.toReal_ofReal (exp_pos _).le] at hh
    simpa [mul_comm] using hh

theorem near_optimal_limit [Nonempty ι]
    {q sN : ℕ → ι → ℝ} {s θ x : ι → ℝ} {xk : ℕ → (ι → ℝ)} {width : ℕ → ℕ}
    {B : ℕ → ℝ} {b p : ℝ} {eps : ℕ → ℝ≥0∞} {D : Set (ι → ℝ)}
    (hθ : ∀ i, 0 < θ i) (htsum : total θ = 1) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hs : ∀ i, 0 ≤ s i) (hsN : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i)))
    (hw : Tendsto width atTop atTop) (hx : Tendsto xk atTop (𝓝 x))
    (hnn : ∀ᶠ k in atTop, ∀ i, 0 ≤ xk k i) (hp : 0 < p) (hb : 0 ≤ b)
    (hB : Tendsto B atTop atTop) (hrate : Tendsto (fun n : ℕ => log (B n)/(n:ℝ)) atTop (𝓝 b))
    (hD : IsClosed D) (h0 : (fun _ => 0) ∈ D) (hAdm : ∀ᶠ k in atTop, xk k ∈ D)
    (hcontract : ∀ v ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*v i) ∈ D)
    (herr : Tendsto eps atTop (𝓝 0))
    (hnear : ∀ᶠ k in atTop, ∀ v ∈ D, (∀ i, 0 ≤ v i) →
      ENNReal.ofReal (gain (sN (width k)) v) + scaledCost p q B (width k) (xk k) ≤
      ENNReal.ofReal (gain (sN (width k)) (xk k)) + scaledCost p q B (width k) v + eps k) :
    x ∈ D ∧ Feasible (angularSet θ b) x ∧
      IsGreatest (gain s '' (D ∩ {y | Feasible (angularSet θ b) y})) (gain s x) := by
  have hX := tendsto_pi_nhds.mp hx
  have hG : Tendsto (fun k => gain (sN (width k)) (xk k)) atTop (𝓝 (gain s x)) :=
    tendsto_finsetSum _ (fun i _ => ((hsN i).comp hw).mul (hX i))
  have hGX := ENNReal.tendsto_ofReal hG
  have hzero n : scaledCost p q B n (fun _ => 0) = 0 := by
    simp [scaledCost,penalty,energy,Real.zero_rpow hp.ne']
  let C := max (gain s x) 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right (gain s x) 0]
  have hG0 : Tendsto (fun k => ENNReal.ofReal (gain (sN (width k)) (xk k)) + eps k) atTop
      (𝓝 (ENNReal.ofReal (gain s x))) := by simpa using hGX.add herr
  have hlt : ENNReal.ofReal (gain s x) < ENNReal.ofReal C :=
    (ENNReal.ofReal_lt_ofReal_iff hC).mpr (by dsimp [C]; linarith [le_max_left (gain s x) 0])
  have hcap : ∀ᶠ k in atTop, scaledCost p q B (width k) (xk k) ≤ ENNReal.ofReal C := by
    filter_upwards [hnear,hG0.eventually_lt_const hlt] with k hnear hk
    have h := hnear (fun _ => 0) h0 (fun _ => le_rfl)
    have h' : scaledCost p q B (width k) (xk k) ≤
        ENNReal.ofReal (gain (sN (width k)) (xk k)) + eps k := by
      simpa [gain,hzero] using h
    exact h'.trans hk.le
  have hf := subsequential_feasibility hθ htsum hq hw hx hnn hp hb hB hrate hcap
  have hDx := hD.mem_of_tendsto hx hAdm
  refine ⟨hDx,hf,⟨⟨x,⟨hDx,hf⟩,rfl⟩,?_⟩⟩
  rintro _ ⟨y,⟨hDy,hy⟩,rfl⟩
  have hstep (a : ℝ) (ha : a ∈ Ioo 0 1) : a * gain s y ≤ gain s x := by
    let v := fun i => a*y i
    have hVn : ∀ i, 0 ≤ v i := fun i => mul_nonneg ha.1.le (hy.1 i)
    have hsmall : Tendsto (fun k => scaledCost p q B (width k) v) atTop (𝓝 0) :=
      (contracted_penalty_vanishes hθ htsum hq hy ha.1.le ha.2 hp (hB.eventually_gt_atTop 0) hrate).comp hw
    have hgv : Tendsto (fun k => gain (sN (width k)) v) atTop (𝓝 (gain s v)) :=
      tendsto_finsetSum _ (fun i _ => ((hsN i).comp hw).mul_const (v i))
    have hright : Tendsto (fun k => ENNReal.ofReal (gain (sN (width k)) (xk k)) +
        scaledCost p q B (width k) v + eps k) atTop (𝓝 (ENNReal.ofReal (gain s x))) := by
      simpa using (hGX.add hsmall).add herr
    have hbound : ∀ᶠ k in atTop, ENNReal.ofReal (gain (sN (width k)) v) ≤
        ENNReal.ofReal (gain (sN (width k)) (xk k)) + scaledCost p q B (width k) v + eps k := by
      filter_upwards [hnear] with k hk
      exact le_self_add.trans (hk v (hcontract y hDy a ha) hVn)
    have hg := le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal hgv) hright hbound
    have hgx : 0 ≤ gain s x := Finset.sum_nonneg (fun i _ => mul_nonneg (hs i) (hf.1 i))
    have hid : gain s v = a * gain s y := by
      unfold gain v
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [← hid]
    exact (ENNReal.ofReal_le_ofReal_iff hgx).mp hg
  have hlim : Tendsto (fun a : ℝ => a * gain s y) (𝓝[<] 1) (𝓝 (1 * gain s y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt.mul continuousAt_const)
  simpa using le_of_tendsto hlim ((show ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo 0 1 from
    Ioo_mem_nhdsLT zero_lt_one).mono hstep)

end MuonOutlier.AngularOptimum
