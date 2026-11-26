import MuonOutlier.GaussianNear

/-! Uniform coercivity, selection of approximate optimizers, and convergence
of the finite-width Gaussian powered-hinge block problem (Lemma G.3). -/
namespace MuonOutlier.GaussianOptimum
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open MuonOutlier.BlockDual MuonOutlier.BlockProbability MuonOutlier.GaussianNear
open MuonOutlier.GaussianRecovery MuonOutlier.PenaltyLimits

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- All update scales have finite expected cost at each sufficiently large
width. The exceptional initial widths never enter the convergence result. -/
theorem eventually_cost_finite {θ : ι → ℝ} {q : ℕ → ι → ℝ} (p : ℝ) (B : ℕ → ℝ)
    (hp : 0 < p) (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i))) :
    ∀ᶠ n in atTop, ∀ x, scaledCost p q B n x ≠ ∞ := by
  classical
  have hqn := eventually_all.mpr (fun i => (hq i).eventually_const_lt (hθ i))
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hqn,hn.eventually_gt_atTop 0,hn.eventually_gt_atTop (8*p)] with n hqn hn0 hnp
  intro x
  let μ := blockLaw n (q n) (fun _ => (n:ℝ)/2)
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure ((n:ℝ)*q n i/2) ((n:ℝ)/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (div_pos (mul_pos hn0 (hqn i)) (by norm_num)) (div_pos hn0 (by norm_num))
  let _ : IsProbabilityMeasure μ := by unfold μ blockLaw; infer_instance
  let T := {z : ι → ℝ | ∃ i, 1 ≤ z i}
  have hT : MeasurableSet T := by
    have he : T = ⋃ i, {z : ι → ℝ | 1 ≤ z i} := by ext; simp [T]
    rw [he]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (measurable_pi_apply i))
  let A := ∑ i, x i^2
  let C := ENNReal.ofReal (sqrt A ^ p)
  let g := fun z => ENNReal.ofReal (penalty p x z)
  have hout (z : ι → ℝ) (hz : z ∉ T) : g z ≤ C := by
    have hE : energy z x ≤ A := by
      apply Finset.sum_le_sum
      intro i _
      have hi : z i ≤ 1 := le_of_not_ge (fun h => hz ⟨i,h⟩)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (sq_nonneg (x i))
    apply ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_left _ _) _ hp.le)
    exact max_le (sqrt_nonneg _) (by linarith [sqrt_le_sqrt hE])
  have hsplit : (∫⁻ z,g z ∂μ) ≤ C + ∫⁻ z in T,g z ∂μ := by
    have hpt (z : ι → ℝ) : g z ≤ C + T.indicator g z := by
      by_cases hz : z ∈ T
      · rw [indicator_of_mem hz]; exact le_add_self
      · simpa [indicator_of_notMem hz] using hout z hz
    exact (lintegral_mono hpt).trans (by rw [lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, lintegral_indicator hT])
  have htail := block_weighted_tail (y := x) hn0 hqn hp.le hnp.le (by rfl : (1:ℝ) ≤ 1)
  have htfin : (∫⁻ z in T,g z ∂μ) ≠ ∞ := (lt_of_le_of_lt htail
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top))))).ne
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  exact (hsplit.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, htfin⟩))).ne

/-- Finite-width objective at all widths where the cost is finite. -/
noncomputable def score (p : ℝ) (q sN : ℕ → ι → ℝ) (B : ℕ → ℝ) (n : ℕ) (x : ι → ℝ) : ℝ :=
  gain (sN n) x - (scaledCost p q B n x).toReal

/-- Coercivity from the actual Gaussian law. A typical rectangle has mass
at least 1/2. Throughout that rectangle the radius is bounded below by a
fixed positive multiple of the largest coordinate of x; sufficiently
large coordinates therefore force score below -1. -/
theorem uniform_coercivity {θ : ι → ℝ} {q sN : ℕ → ι → ℝ} {p : ℝ} {B : ℕ → ℝ}
    (hp : 1 ≤ p) (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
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
  filter_upwards [typical_event_mass hθ hq hO htO, hsN, hB.eventually_gt_atTop (8/a),
    eventually_cost_finite p B (zero_lt_one.trans_le hp) hθ hq] with n hmass hs hbn hfin
  intro x hx hscore
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  suffices h : x i ≤ K from fun l => (hi l (Finset.mem_univ l)).trans h
  by_contra! h
  have hlarge : 4 < a*x i := by
    have := (div_lt_iff₀ ha).mp ((le_max_right 1 (4/a)).trans_lt h)
    linarith
  have hB0 : 0 < B n := (div_pos (by norm_num) ha).trans hbn
  let μ := blockLaw n (q n) (fun _ => (n:ℝ)/2)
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


/-- Gaussian block-model assumptions of G.3. The coefficients q_n are the
dimension fractions, s_n are the normalized spectral masses. -/
structure Regime (ι : Type*) [Fintype ι] where
  q : ℕ → ι → ℝ
  sN : ℕ → ι → ℝ
  theta : ι → ℝ
  s : ι → ℝ
  B : ℕ → ℝ
  p : ℝ
  b : ℝ
  power : 1 ≤ p
  rate_nonneg : 0 ≤ b
  fractions_pos : ∀ i, 0 < theta i
  masses_pos : ∀ i, 0 < s i
  masses : ∀ᶠ n in atTop, (∀ i, 0 ≤ sN n i) ∧ ∑ i, sN n i = 1
  fractions_limit : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (theta i))
  masses_limit : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i))
  budget_growth : Tendsto B atTop atTop
  budget_rate : Tendsto (fun n : ℕ => log (B n)/(n:ℝ)) atTop (𝓝 b)

/-- Coordinate sign constraints and the chosen class of block scales. -/
def allowed (D : Set (ι → ℝ)) : Set (ι → ℝ) := D ∩ {x | ∀ i, 0 ≤ x i}

noncomputable def optimum (P : Regime ι) (D : Set (ι → ℝ)) (n : ℕ) : ℝ :=
  sSup (score P.p P.q P.sN P.B n '' allowed D)

omit [Nonempty ι] in
/-- Linear gain is bounded by any common upper bound on all update scales. -/
theorem gain_le_cap {s x : ι → ℝ} {K : ℝ} (hs : ∀ i, 0 ≤ s i) (h1 : ∑ i, s i = 1)
    (hx : ∀ i, x i ≤ K) : gain s x ≤ K := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hx j) (hs j))
  simpa [gain, ← Finset.sum_mul, h1] using hh

omit [Nonempty ι] in
theorem score_zero (P : Regime ι) (n : ℕ) : score P.p P.q P.sN P.B n (fun _ => 0) = 0 := by
  have hp : 0 < P.p := zero_lt_one.trans_le P.power
  simp [score,gain,scaledCost,penalty,energy,Real.zero_rpow hp.ne']

/-- A common real upper bound on the finite-width score images follows from
the coordinate bounds and the negative score of every remaining competitor. -/
theorem eventual_bddAbove (P : Regime ι) (D : Set (ι → ℝ)) :
    ∀ᶠ n in atTop, BddAbove (score P.p P.q P.sN P.B n '' allowed D) := by
  obtain ⟨K,hK,hbox⟩ := uniform_coercivity P.power P.fractions_pos P.fractions_limit P.masses P.budget_growth
  filter_upwards [hbox,P.masses] with n hk hm
  refine ⟨K,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : -1 ≤ score P.p P.q P.sN P.B n x
  · have hl := gain_le_cap hm.1 hm.2 (hk x hx.2 h)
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
  obtain ⟨K,hK,hbox⟩ := uniform_coercivity P.power P.fractions_pos P.fractions_limit P.masses P.budget_growth
  refine ⟨K,hK,?_⟩
  filter_upwards [hx,hnear,hbox,eventual_bddAbove P D,herr.eventually_lt_const zero_lt_one] with n ha hn hk hb he
  have hpos : 0 ≤ optimum P D n := le_csSup hb (zero_mem_scores P h0 n)
  have hs : -1 ≤ score P.p P.q P.sN P.B n (x n) := by linarith
  exact fun i => ⟨ha.2 i, hk _ ha.2 hs i⟩

omit [Nonempty ι] in
/-- The constrained deterministic maximum is attained in every closed scale
class containing zero. The constraint at the typical energy bounds each
candidate coordinate by 1 / sqrt(theta_i). -/
theorem limit_max_exists (P : Regime ι) {D : Set (ι → ℝ)} (hD : IsClosed D)
    (h0 : (fun _ => 0) ∈ D) :
    ∃ v, IsGreatest (gain P.s '' (D ∩ {x | Feasible (gaussianSet P.theta P.b) x})) v := by
  let A := D ∩ {x | Feasible (gaussianSet P.theta P.b) x}
  have htyp : P.theta ∈ gaussianSet P.theta P.b := by
    refine ⟨P.fractions_pos, ?_⟩
    simpa [gaussianRate,fun i => (P.fractions_pos i).ne'] using P.rate_nonneg
  have hc : IsClosed A := by
    have he : A = D ∩ ((⋂ i, {x : ι → ℝ | 0 ≤ x i}) ∩
        ⋂ z : gaussianSet P.theta P.b, {x | energy z x ≤ 1}) := by
      ext x
      simp [A,Feasible]
    rw [he]
    refine hD.inter ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_iInter (fun z => isClosed_le ?_ continuous_const)))
    unfold energy
    fun_prop
  have hA : IsCompact A := by
    apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun i => sqrt (1/P.theta i))).of_isClosed_subset hc
    intro x hx
    refine ⟨hx.2.1,?_⟩
    intro i
    have hi := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => mul_nonneg (P.fractions_pos j).le (sq_nonneg (x j))) (Finset.mem_univ i)
    have h := hi.trans (hx.2.2 _ htyp)
    have hl : x i^2 ≤ 1/P.theta i := (le_div_iff₀ (P.fractions_pos i)).mpr (by linarith)
    simpa only [Real.sqrt_sq (hx.2.1 i)] using Real.sqrt_le_sqrt hl
  have hn : A.Nonempty := ⟨fun _ => 0,h0,fun _ => le_rfl,by simp [energy]⟩
  have hct : Continuous (gain P.s) := by unfold gain; fun_prop
  obtain ⟨x,hx,hm⟩ := hA.exists_isMaxOn hn hct.continuousOn
  exact ⟨gain P.s x,⟨⟨x,hx,rfl⟩,fun _ ⟨y,hy,he⟩ => he ▸ isMaxOn_iff.mp hm y hy⟩⟩


/-- Place both finite costs on the opposite sides of the real-valued
near-optimality inequality to apply the limit-point theorem. -/
theorem split_costs {a b e : ℝ} {ca cb : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hca : ca ≠ ∞) (hcb : cb ≠ ∞) (h : a-ca.toReal ≤ b-cb.toReal+e) :
    ENNReal.ofReal a + cb ≤ ENNReal.ofReal b + ca + ENNReal.ofReal e := by
  calc
    _ = ENNReal.ofReal (a+cb.toReal) := by rw [ENNReal.ofReal_add ha ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hcb]
    _ ≤ ENNReal.ofReal (b+ca.toReal+e) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by rw [ENNReal.ofReal_add (add_nonneg hb ENNReal.toReal_nonneg) he,
      ENNReal.ofReal_add hb ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hca]

/-- A real-valued objective within a vanishing absolute error of the actual
finite-width supremum attains the deterministic maximum at every limit point. -/
theorem near_limit (P : Regime ι) {D : Set (ι → ℝ)} (hD : IsClosed D)
    (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D)
    {w : ℕ → ℕ} {xk : ℕ → ι → ℝ} {x : ι → ℝ} {err : ℕ → ℝ}
    (hw : Tendsto w atTop atTop) (hx : Tendsto xk atTop (𝓝 x)) (he : Tendsto err atTop (𝓝 0))
    (hep : ∀ᶠ k in atTop, 0 ≤ err k) (hadm : ∀ᶠ k in atTop, xk k ∈ allowed D)
    (hnear : ∀ᶠ k in atTop, optimum P D (w k)-err k ≤ score P.p P.q P.sN P.B (w k) (xk k)) :
    x ∈ D ∧ Feasible (gaussianSet P.theta P.b) x ∧
      IsGreatest (gain P.s '' (D ∩ {z | Feasible (gaussianSet P.theta P.b) z})) (gain P.s x) := by
  have hfinite := eventually_cost_finite P.p P.B (zero_lt_one.trans_le P.power) P.fractions_pos P.fractions_limit
  apply near_optimal_limit P.fractions_pos P.fractions_limit (fun i => (P.masses_pos i).le) P.masses_limit
    hw hx (hadm.mono (fun k hk => hk.2)) (zero_lt_one.trans_le P.power) P.rate_nonneg P.budget_growth
    P.budget_rate hD h0 (hadm.mono (fun k hk => hk.1)) hcon (eps := fun k => ENNReal.ofReal (err k))
    (by simpa using ENNReal.tendsto_ofReal he)
  filter_upwards [hadm,hnear,hep,hw.eventually hfinite,hw.eventually (eventual_bddAbove P D),hw.eventually P.masses]
    with k hak hk he0 hfin hbound hm
  intro y hy hy0
  have hcomp : score P.p P.q P.sN P.B (w k) y ≤ optimum P D (w k) := le_csSup hbound ⟨y,⟨hy,hy0⟩,rfl⟩
  apply split_costs (Finset.sum_nonneg (fun i _ => mul_nonneg (hm.1 i) (hy0 i)))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hm.1 i) (hak.2 i))) he0 (hfin _) (hfin _)
  change score P.p P.q P.sN P.B (w k) y ≤ score P.p P.q P.sN P.B (w k) (xk k) + err k
  linarith

/-- Strict contractions have a real objective converging to their limiting
linear gain, by the unbounded-integral recovery bound. -/
theorem contracted_score_limit (P : Regime ι) {y : ι → ℝ} (hy : Feasible (gaussianSet P.theta P.b) y)
    {a : ℝ} (ha : a ∈ Ioo 0 1) :
    Tendsto (fun n => score P.p P.q P.sN P.B n (fun i => a*y i)) atTop (𝓝 (a * gain P.s y)) := by
  have hlin : Tendsto (fun n => gain (P.sN n) (fun i => a*y i)) atTop (𝓝 (gain P.s (fun i => a*y i))) :=
    tendsto_finsetSum _ (fun i _ => (P.masses_limit i).mul_const _)
  have hc := contracted_penalty_vanishes P.fractions_pos P.fractions_limit hy ha.1.le ha.2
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
    {v : ℝ} (hv : IsGreatest (gain P.s '' (D ∩ {x | Feasible (gaussianSet P.theta P.b) x})) v) :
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


/-- The complete value, boundedness and limit-point assertion for one
class of block scales. The subsequence maps can be any cofinal widths. -/
def VariationalLimit (P : Regime ι) (D : Set (ι → ℝ)) : Prop :=
  ∃ v, IsGreatest (gain P.s '' (D ∩ {x | Feasible (gaussianSet P.theta P.b) x})) v ∧
    Tendsto (optimum P D) atTop (𝓝 v) ∧
    (∀ x : ℕ → ι → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
      (∀ᶠ n in atTop, x n ∈ allowed D) →
      (∀ᶠ n in atTop, optimum P D n - err n ≤ score P.p P.q P.sN P.B n (x n)) →
      ∃ K > 0, ∀ᶠ n in atTop, ∀ i, 0 ≤ x n i ∧ x n i ≤ K) ∧
    (∀ w : ℕ → ℕ, ∀ xk : ℕ → ι → ℝ, ∀ x : ι → ℝ, ∀ err : ℕ → ℝ,
      Tendsto w atTop atTop → Tendsto xk atTop (𝓝 x) → Tendsto err atTop (𝓝 0) →
      (∀ᶠ k in atTop, xk k ∈ allowed D) →
      (∀ᶠ k in atTop, optimum P D (w k) - err k ≤ score P.p P.q P.sN P.B (w k) (xk k)) →
      x ∈ D ∧ Feasible (gaussianSet P.theta P.b) x ∧ gain P.s x = v)

theorem variational_class_limit (P : Regime ι) {D : Set (ι → ℝ)} (hD : IsClosed D)
    (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D) :
    VariationalLimit P D := by
  obtain ⟨v,hv⟩ := limit_max_exists P hD h0
  refine ⟨v,hv,optimum_converges P hD h0 hcon hv,fun _ _ => near_bounded P h0,?_⟩
  intro w xk x err hw hx he ha hn
  have herr : ∀ᶠ k in atTop, 0 ≤ err k := by
    filter_upwards [ha,hn,hw.eventually (eventual_bddAbove P D)] with k hk hnear hbd
    have hh : score P.p P.q P.sN P.B (w k) (xk k) ≤ optimum P D (w k) :=
      le_csSup hbd ⟨_,hk,rfl⟩
    linarith
  obtain ⟨hDx,hf,hm⟩ := near_limit P hD h0 hcon hw hx he herr ha hn
  exact ⟨hDx,hf,hm.unique hv⟩

/-- Common-step scales. Nonnegativity is imposed by `allowed` and
`Feasible`, so this set imposes precisely equality of all coordinates. -/
def common : Set (ι → ℝ) := {x | ∀ i j, x i = x j}

omit [Fintype ι] [Nonempty ι] in
theorem common_closed : IsClosed (common (ι := ι)) := by
  have he : common (ι := ι) = ⋂ i, ⋂ j, {x : ι → ℝ | x i = x j} := by ext; simp [common]
  rw [he]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_eq (continuous_apply i) (continuous_apply j)))

/-- Lemma G.3. Both the unrestricted block class and the common-step ray
enjoy convergence of the finite-width optimum, boundedness of all
o(1)-optimal sequences and optimality of every subsequential limit. -/
theorem gaussian_near_optimal_scales (P : Regime ι) :
    VariationalLimit P univ ∧ VariationalLimit P common := by
  refine ⟨variational_class_limit P isClosed_univ (mem_univ _) (fun _ _ _ _ => mem_univ _),?_⟩
  apply variational_class_limit P common_closed (fun _ _ => rfl)
  intro y hy a _ i j
  exact congrArg (a * ·) (hy i j)

/-- A unique maximizer forces every o(1)-optimal sequence to converge,
rather than only its already convergent subsequences. -/
theorem near_converges_of_unique (P : Regime ι) {D : Set (ι → ℝ)} (hD : IsClosed D)
    (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D)
    {z : ι → ℝ} (hunique : ∀ x ∈ D, Feasible (gaussianSet P.theta P.b) x →
      IsGreatest (gain P.s '' (D ∩ {y | Feasible (gaussianSet P.theta P.b) y})) (gain P.s x) → x = z)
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

/-- The Gaussian block gain converges to its explicit dual value.
Every sequence approaching the unrestricted optimum within o(1)
converges to the coordinate optimizer in G.1. -/
theorem gaussian_block_gain_and_scales (P : Regime ι) :
    ∃ u ∈ gaussianSet P.theta P.b, let v := sqrt (dualSq P.s u)
      let target := fun i => P.s i / (u i * v)
      IsLeast ((fun z => sqrt (dualSq P.s z)) '' gaussianSet P.theta P.b) v ∧
      Feasible (gaussianSet P.theta P.b) target ∧ gain P.s target = v ∧
      IsGreatest (gain P.s '' {y | Feasible (gaussianSet P.theta P.b) y}) v ∧
      Tendsto (optimum P univ) atTop (𝓝 v) ∧
      ∀ x : ℕ → ι → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
        (∀ᶠ n in atTop, ∀ i, 0 ≤ x n i) →
        (∀ᶠ n in atTop, optimum P univ n - err n ≤ score P.p P.q P.sN P.B n (x n)) →
        Tendsto x atTop (𝓝 target) := by
  have htyp : P.theta ∈ gaussianSet P.theta P.b := by
    refine ⟨P.fractions_pos, ?_⟩
    simpa [gaussianRate,fun i => (P.fractions_pos i).ne'] using P.rate_nonneg
  obtain ⟨u,hu,hl,hf,hg,hm,huni⟩ := compact_convex_duality P.masses_pos (gaussianSet_compact P.fractions_pos)
    ⟨_,htyp⟩ (gaussianSet_convex P.fractions_pos) (fun _ hz => hz.1)
  have hV : IsGreatest (gain P.s '' (univ ∩ {y | Feasible (gaussianSet P.theta P.b) y})) (sqrt (dualSq P.s u)) := by
    simpa only [univ_inter] using hm
  refine ⟨u,hu,hl,hf,hg,hm,optimum_converges P isClosed_univ (mem_univ _) (fun _ _ _ _ => mem_univ _) hV,?_⟩
  intro x err he ha hn
  apply near_converges_of_unique P isClosed_univ (mem_univ _) (fun _ _ _ _ => mem_univ _)
    _ he (ha.mono (fun n h => ⟨mem_univ _,h⟩)) hn
  intro z _ hz hmax
  exact huni z hz (hmax.unique hV)

end MuonOutlier.GaussianOptimum
