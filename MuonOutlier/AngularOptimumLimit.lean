import MuonOutlier.AngularOptimum

/-! Variational convergence of the unrestricted spherical block update scales. -/
namespace MuonOutlier.AngularOptimum
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open MuonOutlier.BlockDual MuonOutlier.AngularProbability
open MuonOutlier.GaussianRecovery MuonOutlier.PenaltyLimits
open MuonOutlier.GaussianOptimum (allowed)
variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def score (p : ℝ) (q sN : ℕ → ι → ℝ) (B : ℕ → ℝ) (n : ℕ) (x : ι → ℝ) : ℝ :=
  gain (sN n) x - (scaledCost p q B n x).toReal

/-- Coercivity from the angular law. A typical rectangle has mass
at least 1/2. Throughout that rectangle the radius is bounded below by a
fixed positive multiple of the largest coordinate of x; sufficiently
large coordinates therefore force score below -1. -/
theorem uniform_coercivity {θ : ι → ℝ} {q sN : ℕ → ι → ℝ} {p : ℝ} {B : ℕ → ℝ}
    (hp : 1 ≤ p) (hθ : ∀ i, 0 < θ i) (hsum : total θ = 1) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hsN : ∀ᶠ n in atTop, (∀ i, 0 ≤ sN n i) ∧ ∑ i, sN n i = 1)
    (hB : Tendsto B atTop atTop) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ x, (∀ i, 0 ≤ x i) → -1 ≤ score p q sN B n x → ∀ i, x i ≤ K := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ θ Finset.univ_nonempty
  let a := sqrt (θ j/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos (hθ j) (by norm_num))
  let O := {z : ι → ℝ | ∀ i, θ i/2 < z i}
  have hO : IsOpen O := by
    have he : O = ⋂ i, {z : ι → ℝ | θ i/2 < z i} := by ext; simp [O]
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have htO : θ ∈ O := fun i => by linarith [hθ i]
  let K := max 1 (4/a)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  filter_upwards [typical hθ hsum hq hO htO, hsN, hB.eventually_gt_atTop (8/a),
    eventually_cost_finite p B (zero_lt_one.trans_le hp) hθ hq] with n hmass hs hbn hfin
  intro x hx hscore
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  suffices h : x i ≤ K from fun l => (hi l (Finset.mem_univ l)).trans h
  by_contra! h
  have hlarge : 4 < a*x i := by
    have := (div_lt_iff₀ ha).mp ((le_max_right 1 (4/a)).trans_lt h)
    linarith
  have hB0 : 0 < B n := (div_pos (by norm_num) ha).trans hbn
  let μ := law q n
  let g := fun z => ENNReal.ofReal (penalty p x z)
  let d := a*x i/2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hevent (z : ι → ℝ) (hz : z ∈ O) : d ≤ penalty p x z := by
    have hzpos l : 0 < z l := (div_pos (hθ l) (by norm_num)).trans (hz l)
    have hzmin : θ j/2 ≤ z i := (div_le_div_of_nonneg_right (hj i (Finset.mem_univ i)) (by norm_num)).trans (hz i).le
    have h1 := Finset.single_le_sum (s := Finset.univ)
      (fun l _ => mul_nonneg (hzpos l).le (sq_nonneg (x l))) (Finset.mem_univ i)
    have h2 : a*x i ≤ sqrt (energy z x) := by
      have he : (a*x i)^2 ≤ energy z x := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (hθ j).le (by norm_num))]
        exact (mul_le_mul_of_nonneg_right hzmin (sq_nonneg _)).trans h1
      simpa only [Real.sqrt_sq (mul_nonneg ha.le (hx i))] using sqrt_le_sqrt he
    have hh := powered_hinge_lower (sqrt (energy z x)) p hp
    rw [max_comm] at hh
    change d ≤ max 0 (sqrt (energy z x)-1)^p
    dsimp [d]
    linarith
  have hcost : ENNReal.ofReal (B n*d/2) ≤ scaledCost p q B n x := by
    have hpt : O.indicator (fun _ => ENNReal.ofReal d) ≤ g := by
      intro z
      by_cases hz : z ∈ O
      · rw [indicator_of_mem hz]; exact ENNReal.ofReal_le_ofReal (hevent z hz)
      · simp [indicator_of_notMem hz]
    have hh := lintegral_mono (μ := μ) hpt
    rw [lintegral_indicator hO.measurableSet, setLIntegral_const] at hh
    have hbase : ENNReal.ofReal d * ENNReal.ofReal (1/2) ≤ ∫⁻ z,g z ∂μ :=
      (mul_le_mul_of_nonneg_left hmass bot_le).trans hh
    have heq : B n * d / 2 = B n*(d*(1/2)) := by ring
    rw [heq, ENNReal.ofReal_mul hB0.le, ENNReal.ofReal_mul hd]
    exact mul_le_mul_of_nonneg_left hbase bot_le
  have hR := ENNReal.toReal_mono (hfin x) hcost
  rw [ENNReal.toReal_ofReal (by positivity)] at hR
  have hlinear : gain (sN n) x ≤ x i := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (hs.1 j))
    simpa [gain, ← Finset.sum_mul, hs.2] using hh
  have hba := (div_lt_iff₀ ha).mp hbn
  change -1 ≤ gain (sN n) x - (scaledCost p q B n x).toReal at hscore
  dsimp [d] at hR
  have hx1 := (le_max_left 1 (4/a)).trans_lt h
  nlinarith [mul_le_mul_of_nonneg_right hba.le (hx i)]



/-- The limiting block-dimension fractions of the sphere sum to one. -/
structure Regime (ι : Type*) [Fintype ι] extends GaussianOptimum.Regime ι where
  total_fractions : total theta = 1

noncomputable def optimum (P : Regime ι) (D : Set (ι → ℝ)) (n : ℕ) : ℝ :=
  sSup (score P.p P.q P.sN P.B n '' allowed D)

omit [Nonempty ι] in
theorem score_zero (P : Regime ι) (n : ℕ) : score P.p P.q P.sN P.B n (fun _ => 0) = 0 := by
  have hp : 0 < P.p := zero_lt_one.trans_le P.power
  simp [score,gain,scaledCost,penalty,energy,Real.zero_rpow hp.ne']

/-- A common real upper bound on the finite-width score images follows from
the coordinate bounds and the negative score of every remaining competitor. -/
theorem eventual_bddAbove (P : Regime ι) (D : Set (ι → ℝ)) :
    ∀ᶠ n in atTop, BddAbove (score P.p P.q P.sN P.B n '' allowed D) := by
  obtain ⟨K,hK,hbox⟩ := uniform_coercivity P.power P.fractions_pos P.total_fractions P.fractions_limit P.masses P.budget_growth
  filter_upwards [hbox,P.masses] with n hk hm
  refine ⟨K,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : -1 ≤ score P.p P.q P.sN P.B n x
  · have hl := GaussianOptimum.gain_le_cap hm.1 hm.2 (hk x hx.2 h)
    unfold score
    linarith [ENNReal.toReal_nonneg (a := scaledCost P.p P.q P.B n x)]
  · exact (lt_of_not_ge h).le.trans (by linarith)

omit [Nonempty ι] in
theorem zero_mem_scores (P : Regime ι) {D : Set (ι → ℝ)} (h0 : (fun _ => 0) ∈ D) (n : ℕ) :
    0 ∈ score P.p P.q P.sN P.B n '' allowed D :=
  ⟨fun _ => 0, ⟨h0,fun _ => le_rfl⟩, score_zero P n⟩

/-- An o(1)-optimal sequence has uniformly bounded coordinates eventually,
with one bound independent of which sequence is selected. -/
theorem near_bounded (P : Regime ι) {D : Set (ι → ℝ)} (h0 : (fun _ => 0) ∈ D)
    {x : ℕ → ι → ℝ} {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, x n ∈ allowed D)
    (hnear : ∀ᶠ n in atTop, optimum P D n - err n ≤ score P.p P.q P.sN P.B n (x n)) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ i, 0 ≤ x n i ∧ x n i ≤ K := by
  obtain ⟨K,hK,hbox⟩ := uniform_coercivity P.power P.fractions_pos P.total_fractions P.fractions_limit P.masses P.budget_growth
  refine ⟨K,hK,?_⟩
  filter_upwards [hx,hnear,hbox,eventual_bddAbove P D,herr.eventually_lt_const zero_lt_one] with n ha hn hk hb he
  have hpos : 0 ≤ optimum P D n := le_csSup hb (zero_mem_scores P h0 n)
  have hs : -1 ≤ score P.p P.q P.sN P.B n (x n) := by linarith
  exact fun i => ⟨ha.2 i, hk _ ha.2 hs i⟩


theorem near_limit (P : Regime ι) {D : Set (ι → ℝ)} (hD : IsClosed D)
    (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D)
    {w : ℕ → ℕ} {xk : ℕ → ι → ℝ} {x : ι → ℝ} {err : ℕ → ℝ}
    (hw : Tendsto w atTop atTop) (hx : Tendsto xk atTop (𝓝 x)) (he : Tendsto err atTop (𝓝 0))
    (hep : ∀ᶠ k in atTop, 0 ≤ err k) (hadm : ∀ᶠ k in atTop, xk k ∈ allowed D)
    (hnear : ∀ᶠ k in atTop, optimum P D (w k)-err k ≤ score P.p P.q P.sN P.B (w k) (xk k)) :
    x ∈ D ∧ Feasible (angularSet P.theta P.b) x ∧
      IsGreatest (gain P.s '' (D ∩ {z | Feasible (angularSet P.theta P.b) z})) (gain P.s x) := by
  have hfinite := eventually_cost_finite P.p P.B (zero_lt_one.trans_le P.power) P.fractions_pos P.fractions_limit
  apply near_optimal_limit P.fractions_pos P.total_fractions P.fractions_limit (fun i => (P.masses_pos i).le) P.masses_limit
    hw hx (hadm.mono (fun k hk => hk.2)) (zero_lt_one.trans_le P.power) P.rate_nonneg P.budget_growth
    P.budget_rate hD h0 (hadm.mono (fun k hk => hk.1)) hcon (eps := fun k => ENNReal.ofReal (err k))
    (by simpa using ENNReal.tendsto_ofReal he)
  filter_upwards [hadm,hnear,hep,hw.eventually hfinite,hw.eventually (eventual_bddAbove P D),hw.eventually P.masses]
    with k hak hk he0 hfin hbound hm
  intro y hy hy0
  have hcomp : score P.p P.q P.sN P.B (w k) y ≤ optimum P D (w k) := le_csSup hbound ⟨y,⟨hy,hy0⟩,rfl⟩
  apply GaussianOptimum.split_costs (Finset.sum_nonneg (fun i _ => mul_nonneg (hm.1 i) (hy0 i)))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hm.1 i) (hak.2 i))) he0 (hfin _) (hfin _)
  change score P.p P.q P.sN P.B (w k) y ≤ score P.p P.q P.sN P.B (w k) (xk k) + err k
  linarith

/-- Strict contractions have a real objective converging to their limiting
linear gain, by the angular recovery bound. -/
theorem contracted_score_limit (P : Regime ι) {y : ι → ℝ} (hy : Feasible (angularSet P.theta P.b) y)
    {a : ℝ} (ha : a ∈ Ioo 0 1) :
    Tendsto (fun n => score P.p P.q P.sN P.B n (fun i => a*y i)) atTop (𝓝 (a * gain P.s y)) := by
  have hlin : Tendsto (fun n => gain (P.sN n) (fun i => a*y i)) atTop (𝓝 (gain P.s (fun i => a*y i))) :=
    tendsto_finsetSum _ (fun i _ => (P.masses_limit i).mul_const _)
  have hc := contracted_penalty_vanishes P.fractions_pos P.total_fractions P.fractions_limit hy ha.1.le ha.2
    (zero_lt_one.trans_le P.power) (P.budget_growth.eventually_gt_atTop 0) P.budget_rate
  have hreal : Tendsto (fun n => (scaledCost P.p P.q P.B n (fun i => a*y i)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, scaledCost, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hc
  have hid : gain P.s (fun i => a*y i) = a * gain P.s y := by
    unfold gain; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  simpa only [score, hid, sub_zero] using hlin.sub hreal

/-- Complete convergence of the optimal values. A lower bound follows from
recovery at a contraction of an attaining limiting scale. For the upper
bound, one optimizer approximant is selected at each width, coercivity
provides a compact box, and every cluster point attains the limiting value. -/
theorem optimum_converges (P : Regime ι) {D : Set (ι → ℝ)} (hD : IsClosed D)
    (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D)
    {v : ℝ} (hv : IsGreatest (gain P.s '' (D ∩ {x | Feasible (angularSet P.theta P.b) x})) v) :
    Tendsto (optimum P D) atTop (𝓝 v) := by
  classical
  let eps := fun n : ℕ => 1/((n:ℝ)+1)
  have heps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hep n : 0 < eps n := by dsimp [eps]; positivity
  have hsel n : ∃ x ∈ allowed D, optimum P D n - eps n < score P.p P.q P.sN P.B n x := by
    have hn := zero_mem_scores P h0 n
    have hlt : optimum P D n - eps n < optimum P D n := sub_lt_self _ (hep n)
    obtain ⟨a,⟨x,hx,heq⟩,hax⟩ := exists_lt_of_lt_csSup ⟨0,hn⟩ hlt
    exact ⟨x,hx,heq ▸ hax⟩
  choose x ha hnear using hsel
  obtain ⟨K,_,hbox⟩ := near_bounded P h0 heps (Eventually.of_forall ha) (Eventually.of_forall (fun n => (hnear n).le))
  obtain ⟨y,⟨hyD,hy⟩,hyv⟩ := hv.1
  apply tendsto_order.mpr
  constructor
  · intro c hcv
    have hcont : ContinuousAt (fun a : ℝ => a * v) 1 := continuous_id.continuousAt.mul continuousAt_const
    have hev : ∀ᶠ a in 𝓝[<] (1:ℝ), c < a*v :=
      (continuousAt_const.eventually_lt hcont (by simpa using hcv)).filter_mono nhdsWithin_le_nhds
    obtain ⟨a,ha',hc'⟩ := ((show ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and hev).exists
    have hrec := contracted_score_limit P hy ha'
    rw [hyv] at hrec
    filter_upwards [hrec.eventually_const_lt hc', eventual_bddAbove P D] with n hs hbd
    exact hs.trans_le (le_csSup hbd ⟨_, ⟨hcon _ hyD a ha',fun i => mul_nonneg ha'.1.le (hy.1 i)⟩,rfl⟩)
  · intro c hvc
    by_contra hn
    obtain ⟨w,hwm,hwbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    have hw := hwm.tendsto_atTop
    have hevent : ∀ᶠ k in atTop, x (w k) ∈ Icc (0:ι → ℝ) (fun _ => K) :=
      (hw.eventually hbox).mono (fun k hk => ⟨fun i => (hk i).1,fun i => (hk i).2⟩)
    obtain ⟨z,_,u,hum,hlim⟩ := isCompact_Icc.tendsto_subseq' hevent.frequently
    let w' := w ∘ u
    have hwu : Tendsto w' atTop atTop := hw.comp hum.tendsto_atTop
    have hzlim : Tendsto (fun k => x (w' k)) atTop (𝓝 z) := hlim
    have hend := near_limit P hD h0 hcon hwu hzlim (heps.comp hwu)
      (Eventually.of_forall (fun k => (hep (w' k)).le)) (Eventually.of_forall (fun k => ha (w' k)))
      (Eventually.of_forall (fun k => (hnear (w' k)).le))
    have hzg := hend.2.2.unique hv
    have hlinear : Tendsto (fun k => gain (P.sN (w' k)) (x (w' k))) atTop (𝓝 (gain P.s z)) :=
      tendsto_finsetSum _ (fun i _ => ((P.masses_limit i).comp hwu).mul (tendsto_pi_nhds.mp hzlim i))
    have hcv : c ≤ gain P.s z := by
      have ht := hlinear.add (heps.comp hwu)
      have hevery k : c ≤ gain (P.sN (w' k)) (x (w' k)) + eps (w' k) := by
        have hge := le_of_not_gt (hwbad (u k))
        have hmax := hnear (w' k)
        have hcost := ENNReal.toReal_nonneg (a := scaledCost P.p P.q P.B (w' k) (x (w' k)))
        change c ≤ optimum P D (w' k) at hge
        unfold score at hmax
        linarith
      simpa only [add_zero] using ge_of_tendsto ht (Eventually.of_forall hevery)
    linarith



/-- A unique maximizer forces every o(1)-optimal sequence to converge,
rather than only its already convergent subsequences. -/
theorem near_converges_of_unique (P : Regime ι) {D : Set (ι → ℝ)} (hD : IsClosed D)
    (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D)
    {z : ι → ℝ} (hunique : ∀ x ∈ D, Feasible (angularSet P.theta P.b) x →
      IsGreatest (gain P.s '' (D ∩ {y | Feasible (angularSet P.theta P.b) y})) (gain P.s x) → x = z)
    {x : ℕ → ι → ℝ} {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, x n ∈ allowed D)
    (hn : ∀ᶠ n in atTop, optimum P D n - err n ≤ score P.p P.q P.sN P.B n (x n)) :
    Tendsto x atTop (𝓝 z) := by
  obtain ⟨K,_,hbox⟩ := near_bounded P h0 herr ha hn
  have he : ∀ᶠ n in atTop, 0 ≤ err n := by
    filter_upwards [ha,hn,eventual_bddAbove P D] with n hax hnear hbd
    have hl : score P.p P.q P.sN P.B n (x n) ≤ optimum P D n := le_csSup hbd ⟨_,hax,rfl⟩
    linarith
  apply tendsto_of_subseq_tendsto
  intro w hw
  have hK : ∀ᶠ k in atTop, x (w k) ∈ Icc (0:ι→ℝ) (fun _ => K) :=
    (hw.eventually hbox).mono (fun k hk => ⟨fun i => (hk i).1,fun i => (hk i).2⟩)
  obtain ⟨v,_,u,hum,hv⟩ := isCompact_Icc.tendsto_subseq' hK.frequently
  have hwu := hw.comp hum.tendsto_atTop
  obtain ⟨hvD,hvf,hvm⟩ := near_limit P hD h0 hcon hwu hv (herr.comp hwu)
    (hwu.eventually he) (hwu.eventually ha) (hwu.eventually hn)
  exact ⟨u,(hunique v hvD hvf hvm) ▸ hv⟩


/-- The E.1 dual variational value, exact unit threshold, and convergence
of all asymptotically optimal block scales for the normalized Gamma law.
The ordinary hinge corresponds to the specialization p=1. -/
theorem angular_block_gain_and_scales (P : Regime ι) :
    ∃ u ∈ angularSet P.theta P.b, let v := sqrt (dualSq P.s u)
      let target := fun i => P.s i / (u i * v)
      IsLeast ((fun z => sqrt (dualSq P.s z)) '' angularSet P.theta P.b) v ∧
      Feasible (angularSet P.theta P.b) target ∧ gain P.s target = v ∧
      IsGreatest (gain P.s '' {y | Feasible (angularSet P.theta P.b) y}) v ∧
      (∀ w ∈ angularSet P.theta P.b, IsMinOn (fun z => sqrt (dualSq P.s z)) (angularSet P.theta P.b) w → w = u) ∧
      (∀ y, Feasible (angularSet P.theta P.b) y → gain P.s y = v → y = target) ∧
      (P.b = 0 → u = P.theta) ∧ (v = 1 ↔ angularRate P.theta P.s ≤ P.b) ∧
      Tendsto (optimum P univ) atTop (𝓝 v) ∧
      ∀ x : ℕ → ι → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
        (∀ᶠ n in atTop, ∀ i, 0 ≤ x n i) →
        (∀ᶠ n in atTop, optimum P univ n - err n ≤ score P.p P.q P.sN P.B n (x n)) →
        Tendsto x atTop (𝓝 target) := by
  have hsum : ∑ i, P.s i = 1 := by
    have hlim := tendsto_finsetSum Finset.univ (fun i _ => P.masses_limit i)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (P.masses.mono (fun _ hm => hm.2.symm)))
  obtain ⟨u,hu,hl,hf,hg,hm,huni,hthreshold⟩ := angular_optimum P.masses_pos hsum P.fractions_pos P.total_fractions P.rate_nonneg
  have hV : IsGreatest (gain P.s '' (univ ∩ {y | Feasible (angularSet P.theta P.b) y})) (sqrt (dualSq P.s u)) := by
    simpa only [univ_inter] using hm
  have hmin {w : ι → ℝ} (h : IsMinOn (fun z => sqrt (dualSq P.s z)) (angularSet P.theta P.b) w) :
      IsMinOn (dualSq P.s) (angularSet P.theta P.b) w := by
    apply isMinOn_iff.mpr
    intro z hz
    have hpos : 0 ≤ dualSq P.s z := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hz.1 i).le)
    exact (Real.sqrt_le_sqrt_iff hpos).mp (isMinOn_iff.mp h z hz)
  have huMin : IsMinOn (fun z => sqrt (dualSq P.s z)) (angularSet P.theta P.b) u :=
    isMinOn_iff.mpr (fun z hz => hl.2 ⟨_,hz,rfl⟩)
  have hu0 : P.b = 0 → u = P.theta := by
    intro hb
    have hz := hu
    rw [hb,angularSet_eq_gaussian_slice P.fractions_pos P.total_fractions,gaussian_zero_budget P.fractions_pos] at hz
    exact mem_singleton_iff.mp hz.1
  refine ⟨u,hu,hl,hf,hg,hm,fun w hw hminw => unique_dual_minimizer P.masses_pos
    (angularSet_compact_convex P.fractions_pos P.total_fractions).2 (fun _ h => h.1)
    hw hu (hmin hminw) (hmin huMin),huni,hu0,hthreshold,optimum_converges P isClosed_univ (mem_univ _) (fun _ _ _ _ => mem_univ _) hV,?_⟩
  intro x err he ha hn
  apply near_converges_of_unique P isClosed_univ (mem_univ _) (fun _ _ _ _ => mem_univ _)
    _ he (ha.mono (fun n h => ⟨mem_univ _,h⟩)) hn
  intro z _ hz hmax
  exact huni z hz (hmax.unique hV)


omit [Nonempty ι] in
/-- The finite-width score in the paper's real-valued expectation notation. -/
theorem score_eq_expectation {q sN : ℕ → ι → ℝ} {B : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (n : ℕ) (hB : 0 ≤ B n) (x : ι → ℝ) :
    score p q sN B n x = gain (sN n) x - B n * ∫ z, penalty p x z ∂law q n := by
  have hm : Continuous (penalty p x) := by unfold penalty energy; fun_prop (disch := positivity)
  have hn : 0 ≤ᵐ[law q n] penalty p x :=
    Eventually.of_forall (fun _ => Real.rpow_nonneg (le_max_left _ _) _)
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,score,scaledCost,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hB]

end MuonOutlier.AngularOptimum
