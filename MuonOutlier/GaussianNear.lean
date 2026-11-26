import MuonOutlier.GaussianRecovery
import MuonOutlier.GaussianKKT
import MuonOutlier.PenaltyLimits

/-! Feasibility of subsequential limits in Lemma G.3. Both finite-rate
regimes are treated for the actual Gaussian block energy laws. -/
namespace MuonOutlier.GaussianNear
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open MuonOutlier.BlockDual MuonOutlier.BlockProbability MuonOutlier.GaussianRecovery

/-- Moving energy z towards the typical energy θ gains slack in its
large-deviation rate. This also handles violations at a positive budget's boundary. -/
theorem mix_rate_bound {ι : Type*} [Fintype ι] {θ z : ι → ℝ} {t : ℝ}
    (hθ : ∀ i, 0 < θ i) (hz : ∀ i, 0 < z i) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    gaussianRate θ (fun i => (1-t)*z i+t*θ i) ≤ (1-t)*gaussianRate θ z := by
  have hterm i :
      ((1-t)*z i+t*θ i - θ i - θ i*log (((1-t)*z i+t*θ i)/θ i)) ≤
      (1-t)*(z i-θ i-θ i*log (z i/θ i)) := by
    have hl := strictConcaveOn_log_Ioi.concaveOn.2
      (show z i/θ i ∈ Ioi (0:ℝ) from div_pos (hz i) (hθ i))
      (show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ)<1)) (sub_nonneg.mpr ht1) ht (by ring)
    change (1-t)*log (z i/θ i)+t*log 1 ≤ log ((1-t)*(z i/θ i)+t*1) at hl
    have he : (1-t)*(z i/θ i)+t*1 = ((1-t)*z i+t*θ i)/θ i := by field_simp [(hθ i).ne']
    rw [he, Real.log_one, mul_zero, add_zero] at hl
    nlinarith [mul_le_mul_of_nonneg_left hl (hθ i).le]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [← Finset.mul_sum] at hs
  unfold gaussianRate
  linarith only [hs]

theorem active_point_below_budget {ι : Type*} [Fintype ι] {θ x z : ι → ℝ} {b : ℝ}
    (hθ : ∀ i, 0 < θ i) (hb : 0 < b) (hz : z ∈ gaussianSet θ b) (hv : 1 < energy z x) :
    ∃ w, (∀ i, 0 < w i) ∧ gaussianRate θ w < b ∧ 1 < energy w x := by
  let mix (t : ℝ) := fun i => (1-t)*z i+t*θ i
  have he : ContinuousAt (fun t => energy (mix t) x) 0 := by dsimp [energy,mix]; fun_prop
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < energy (mix t) x :=
    (continuousAt_const.eventually_lt he (by simpa [mix] using hv)).filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hE⟩ := (hI.and hnear).exists
  refine ⟨mix t, fun i => add_pos (mul_pos (sub_pos.mpr ht.2) (hz.1 i)) (mul_pos ht.1 (hθ i)), ?_, hE⟩
  have hbd := mix_rate_bound hθ hz.1 ht.1.le ht.2.le
  exact hbd.trans_lt (by nlinarith [mul_le_mul_of_nonneg_left hz.2 (sub_pos.mpr ht.2).le, mul_pos ht.1 hb])

/-- A strict gap in a neighborhood persists along any convergent scales,
with a uniform positive powered penalty on one fixed open event. -/
theorem active_neighborhood {ι : Type*} [Fintype ι] {x z : ι → ℝ} {p : ℝ}
    {xk : ℕ → (ι → ℝ)} (hp : 0 < p) (hx : Tendsto xk atTop (𝓝 x))
    (hv : 1 < energy z x) :
    ∃ V : Set (ι → ℝ), IsOpen V ∧ z ∈ V ∧ ∃ a > 0, ∀ᶠ k in atTop, ∀ w ∈ V, a ≤ penalty p (xk k) w := by
  let a := penalty p x z / 2
  have hE : 1 < sqrt (energy z x) := by simpa using Real.sqrt_lt_sqrt (x := (1:ℝ)) zero_le_one hv
  have hpos : 0 < penalty p x z := Real.rpow_pos_of_pos
    (lt_of_lt_of_le (sub_pos.mpr hE) (le_max_right _ _)) _
  have hct : Continuous (fun u : (ι → ℝ) × (ι → ℝ) => penalty p u.1 u.2) := by
    unfold penalty energy
    fun_prop (disch := positivity)
  have hopen := isOpen_lt (continuous_const (y := a)) hct
  have hpair : (x,z) ∈ {u : (ι → ℝ) × (ι → ℝ) | a < penalty p u.1 u.2} := by
    dsimp [a]; linarith
  obtain ⟨U,hU,W,hW,hrect⟩ := mem_nhds_prod_iff.mp (hopen.mem_nhds hpair)
  obtain ⟨V,hVW,hV,hzV⟩ := mem_nhds_iff.mp hW
  refine ⟨V,hV,hzV,a,div_pos hpos (by norm_num),?_⟩
  filter_upwards [hx hU] with k hk
  exact fun w hw => (hrect (show (xk k,w) ∈ U ×ˢ W from ⟨hk,hVW hw⟩)).le

/-- Every fixed open neighborhood of the typical energy has mass at least
one half eventually, including the subexponential budget regime. -/
theorem typical_event_mass {ι : Type*} [Fintype ι] {q : ℕ → ι → ℝ} {θ : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    {V : Set (ι → ℝ)} (hV : IsOpen V) (htV : θ ∈ V) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1/2) ≤ blockLaw n (q n) (fun _ => (n:ℝ)/2) V := by
  let F := Vᶜ
  let K := gaussianSet θ 1 ∩ F
  have hc : IsCompact K := (gaussianSet_compact hθ).inter_right hV.isClosed_compl
  have hcont : ContinuousOn (gaussianRate θ) K := by
    unfold gaussianRate
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro i _
    have hev := (continuous_apply (A := fun _ : ι => ℝ) i).continuousOn (s := K)
    exact (hev.sub continuousOn_const).sub (continuousOn_const.mul ((hev.div_const _).log
      (fun z hz => (div_pos (hz.1.1 i) (hθ i)).ne')))
  have hgap : ∃ d > 0, ∀ z ∈ F, (∀ i, 0 < z i) → d ≤ gaussianRate θ z := by
    by_cases hne : K.Nonempty
    · obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hne hcont
      have hgz : 0 < gaussianRate θ z := by
        by_contra! h
        have hz0 : z ∈ gaussianSet θ 0 := ⟨hz.1.1,h⟩
        rw [gaussian_zero_budget hθ] at hz0
        exact hz.2 ((mem_singleton_iff.mp hz0) ▸ htV)
      refine ⟨_,hgz,?_⟩
      intro w hw hwp
      by_cases h : gaussianRate θ w ≤ 1
      · exact isMinOn_iff.mp hm w ⟨⟨hwp,h⟩,hw⟩
      · exact hz.1.2.trans (le_of_not_ge h)
    · refine ⟨1, zero_lt_one, ?_⟩
      intro w hw hwp
      exact le_of_not_ge (fun hw' => hne ⟨w, ⟨hwp,hw'⟩,hw⟩)
  obtain ⟨d,hd,hfloor⟩ := hgap
  have hhalf := closed_upper hθ hq hV.isClosed_compl (show d/2 < d by linarith) hfloor
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim := tendsto_exp_atBot.comp (hcast.atTop_mul_const_of_neg (show -(d/2)<0 by linarith))
  have hpos : ∀ᶠ n in atTop, ∀ i, 0 < q n i := eventually_all.mpr (fun i => (hq i).eventually_const_lt (hθ i))
  filter_upwards [hhalf, hlim.eventually_lt_const (show (0:ℝ)<1/2 by norm_num), hpos,
    hcast.eventually_gt_atTop 0] with n hcn hen hqn hn
  let μ := blockLaw n (q n) (fun _ => (n:ℝ)/2)
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure ((n:ℝ)*q n i/2) ((n:ℝ)/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (div_pos (mul_pos hn (hqn i)) (by norm_num)) (div_pos hn (by norm_num))
  let _ : IsProbabilityMeasure μ := by unfold μ blockLaw; infer_instance
  have hprob := congrArg ENNReal.toReal (prob_add_prob_compl (μ := μ) hV.measurableSet)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hprob
  have hcnR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcn
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at hcnR
  change exp ((n:ℝ)* -(d/2)) < 1/2 at hen
  rw [mul_neg, ← neg_mul] at hen
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ V)]
  apply ENNReal.ofReal_le_ofReal
  change (μ Vᶜ).toReal ≤ _ at hcnR
  linarith


/-- For a convergent sequence of nonnegative scales, a uniform finite cap
on the scaled costs forces its limit into the full Gaussian feasible set.
The width sequence can be any sequence tending to infinity. -/
theorem subsequential_feasibility {ι : Type*} [Fintype ι] {q : ℕ → ι → ℝ} {θ x : ι → ℝ}
    {xk : ℕ → (ι → ℝ)} {width : ℕ → ℕ} {B : ℕ → ℝ} {b p C : ℝ}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hw : Tendsto width atTop atTop) (hx : Tendsto xk atTop (𝓝 x))
    (hnn : ∀ᶠ k in atTop, ∀ i, 0 ≤ xk k i) (hp : 0 < p) (hb : 0 ≤ b)
    (hB : Tendsto B atTop atTop) (hrate : Tendsto (fun n : ℕ => log (B n)/(n:ℝ)) atTop (𝓝 b))
    (hcap : ∀ᶠ k in atTop, ENNReal.ofReal (B (width k)) *
      (∫⁻ z, ENNReal.ofReal (penalty p (xk k) z) ∂
        blockLaw (width k) (q (width k)) (fun _ => (width k:ℝ)/2)) ≤ ENNReal.ofReal C) :
    Feasible (gaussianSet θ b) x := by
  let μ := fun n : ℕ => blockLaw n (q n) (fun _ => (n:ℝ)/2)
  have hpos : ∀ᶠ n in atTop, ∀ i, 0 < q n i := eventually_all.mpr (fun i => (hq i).eventually_const_lt (hθ i))
  have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n) := by
    filter_upwards [hpos, eventually_gt_atTop (0:ℕ)] with n hpn hn0
    have hn : 0 < (n:ℝ) := by exact_mod_cast hn0
    let _ : ∀ i, IsProbabilityMeasure (gammaMeasure ((n:ℝ)*q n i/2) ((n:ℝ)/2)) :=
      fun i => isProbabilityMeasure_gammaMeasure (div_pos (mul_pos hn (hpn i)) (by norm_num)) (div_pos hn (by norm_num))
    unfold μ blockLaw; infer_instance
  have breach (w : ι → ℝ) (hv : 1 < energy w x)
      (hcost : ∀ V : Set (ι → ℝ), IsOpen V → w ∈ V →
        Tendsto (fun n => B n*((μ n) V).toReal) atTop atTop) : False := by
    obtain ⟨V,hV,hwV,a,ha,hact⟩ := active_neighborhood hp hx hv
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
    rw [gaussian_zero_budget hθ] at hz
    obtain rfl := mem_singleton_iff.mp hz
    apply breach _ hv
    intro V hV htV
    have hmass := typical_event_mass hθ hq hV htV
    have hdiv := hB.atTop_mul_const (by norm_num : (0:ℝ)<1/2)
    apply tendsto_atTop_mono' atTop _ hdiv
    filter_upwards [hmass,hprob,hB.eventually_gt_atTop 0] with n hn hpr hBn
    let _ : IsProbabilityMeasure (μ n) := hpr
    have hr := ENNReal.toReal_mono (measure_ne_top (μ n) V) hn
    rw [ENNReal.toReal_ofReal (by norm_num)] at hr
    exact mul_le_mul_of_nonneg_left hr hBn.le
  · obtain ⟨w,hwpos,hL,hwv⟩ := active_point_below_budget hθ hposb hz hv
    apply breach w hwv
    intro V hV hwV
    let c := (gaussianRate θ w+b)/2
    have hlc : gaussianRate θ w < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    apply MuonOutlier.PenaltyLimits.budget_times_lower_tail (hB.eventually_gt_atTop 0) hrate hcb
    filter_upwards [open_lower hθ hq hwpos hV hwV hlc, hprob] with n hn hpr
    let _ : IsProbabilityMeasure (μ n) := hpr
    have hh := ENNReal.toReal_mono (measure_ne_top (μ n) V) hn
    rw [ENNReal.toReal_ofReal (exp_pos _).le] at hh
    simpa [mul_comm] using hh


/-- Actual scaled expectation of the powered hinge. Extended nonnegative
values allow it to be compared without subtracting infinities. -/
noncomputable def scaledCost {ι : Type*} [Fintype ι] (p : ℝ) (q : ℕ → ι → ℝ)
    (B : ℕ → ℝ) (n : ℕ) (y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (B n) * ∫⁻ z, ENNReal.ofReal (penalty p y z)
    ∂blockLaw n (q n) (fun _ => (n:ℝ)/2)

/-- Limit-point assertion of G.3. The near-optimality inequality compares
the two linear gains and costs after putting both costs on opposite sides,
so it never subtracts two infinities. The update class D may also restrict
the comparison to common scales: only closedness, the zero update and
stability under strict contraction are needed. -/
theorem near_optimal_limit {ι : Type*} [Fintype ι] [Nonempty ι]
    {q sN : ℕ → ι → ℝ} {s θ x : ι → ℝ} {xk : ℕ → (ι → ℝ)} {width : ℕ → ℕ}
    {B : ℕ → ℝ} {b p : ℝ} {eps : ℕ → ℝ≥0∞} {D : Set (ι → ℝ)}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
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
    x ∈ D ∧ Feasible (gaussianSet θ b) x ∧
      IsGreatest (gain s '' (D ∩ {y | Feasible (gaussianSet θ b) y})) (gain s x) := by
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
  have hf := subsequential_feasibility hθ hq hw hx hnn hp hb hB hrate hcap
  have hDx := hD.mem_of_tendsto hx hAdm
  refine ⟨hDx,hf,⟨⟨x,⟨hDx,hf⟩,rfl⟩,?_⟩⟩
  rintro _ ⟨y,⟨hDy,hy⟩,rfl⟩
  have hstep (a : ℝ) (ha : a ∈ Ioo 0 1) : a * gain s y ≤ gain s x := by
    let v := fun i => a*y i
    have hVn : ∀ i, 0 ≤ v i := fun i => mul_nonneg ha.1.le (hy.1 i)
    have hsmall : Tendsto (fun k => scaledCost p q B (width k) v) atTop (𝓝 0) :=
      (contracted_penalty_vanishes hθ hq hy ha.1.le ha.2 hp (hB.eventually_gt_atTop 0) hrate).comp hw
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

end MuonOutlier.GaussianNear
