import MuonOutlier.BlockProbability

/-! Recovery bounds for the unbounded powered hinge of Appendix G. Instead
of invoking a higher-moment estimate, we tilt each marginal rate by a
factor of two. The likelihood absorbs all fixed powers for large widths. -/

namespace MuonOutlier.GaussianRecovery

open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BigOperators
open MuonOutlier.BlockDual MuonOutlier.BlockProbability

/-- Powered hinge charged to block update y at energy z. -/
noncomputable def penalty {ι : Type*} [Fintype ι] (p : ℝ) (y z : ι → ℝ) : ℝ :=
  (max 0 (sqrt (energy z y)-1)) ^ p

/-- The polynomial tail factor supported above D. -/
noncomputable def tailPower (p D : ℝ) : ℝ → ℝ≥0∞ :=
  (Ici D).indicator (fun x => ENNReal.ofReal (x ^ p))

theorem tailPower_measurable (p D : ℝ) : Measurable (tailPower p D) := by
  apply Measurable.indicator _ measurableSet_Ici
  fun_prop

/-- For a gamma block of shape m q/2 and rate m/2, a tilt to rate m/4
controls its truncated p-th moment. The bound is exponentially small
when D is large, uniformly over bounded block fractions. -/
theorem gamma_weighted_tail {m q p D : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hp : 0 ≤ p) (hmp : 8*p ≤ m) (hD : 1 ≤ D) :
    ∫⁻ x, tailPower p D x ∂gammaMeasure (m*q/2) (m/2) ≤
      ENNReal.ofReal (exp (m*(q*log 2/2 - D/8))) := by
  let a := m*q/2
  have hr : 0 < m/2 := by positivity
  have ht : 0 < m/4 := by positivity
  have ha : 0 < a := div_pos (mul_pos hm hq) (by norm_num)
  have hpdf (r : ℝ) : Measurable (gammaPDF a r) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  let C := ENNReal.ofReal (exp (m*(q*log 2/2-D/8)))
  change ∫⁻ x, tailPower p D x ∂(volume.withDensity (gammaPDF a (m/2))) ≤ C
  rw [lintegral_withDensity_eq_lintegral_mul _ (hpdf _) (tailPower_measurable _ _)]
  have hi x : gammaPDF a (m/2) x * tailPower p D x ≤ C * gammaPDF a (m/4) x := by
    by_cases hx : x ∈ Ici D
    · have hx0 : 0 < x := (zero_lt_one.trans_le hD).trans_le hx
      rw [gamma_density_tilt hr ht hx0.le, tailPower, indicator_of_mem hx]
      have hrt : (m/2)/(m/4) = 2 := by field_simp [hm.ne']; ring
      rw [hrt]
      have he : exp (a*log 2 + (m/4-m/2)*x) * x^p ≤ exp (m*(q*log 2/2 - D/8)) := by
        rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlog := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx0) hp
        dsimp [a]
        nlinarith [mul_le_mul_of_nonneg_right hmp hx0.le, mul_le_mul_of_nonneg_left hx hm.le]
      calc
        _ = ENNReal.ofReal (exp (a*log 2 + (m/4-m/2)*x)*x^p) * gammaPDF a (m/4) x := by
          rw [ENNReal.ofReal_mul (exp_pos _).le]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal he) bot_le
    · simp [tailPower,indicator_of_notMem hx]
  calc
    _ ≤ ∫⁻ x, C * gammaPDF a (m/4) x := lintegral_mono hi
    _ = C := by rw [lintegral_const_mul _ (hpdf _), lintegral_gammaPDF_eq_one ha ht, mul_one]

/-- A maximum coordinate controls the entire displacement even if a point
is outside the positive orthant. Here A is the Euclidean length of the
fixed vector of update scales. -/
theorem max_penalty {ι : Type*} [Fintype ι] {p : ℝ} {y z : ι → ℝ} {i : ι}
    (hp : 0 ≤ p) (hi : ∀ j, z j ≤ z i) (hzi : 1 ≤ z i) :
    penalty p y z ≤ (sqrt (∑ j, y j^2))^p * (z i)^p := by
  let A := ∑ j, y j^2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE : energy z y ≤ z i*A := by
    unfold energy A
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _))
  have hi0 := zero_le_one.trans hzi
  have hs : sqrt (energy z y) ≤ sqrt A * z i := by
    apply (sqrt_le_sqrt hE).trans
    rw [Real.sqrt_mul hi0, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hi0, by nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hzi)]⟩) (sqrt_nonneg _)
  have hh : max 0 (sqrt (energy z y)-1) ≤ sqrt A*z i :=
    max_le (mul_nonneg (sqrt_nonneg _) hi0) (by linarith)
  unfold penalty
  rw [← Real.mul_rpow (sqrt_nonneg A) hi0]
  exact Real.rpow_le_rpow (le_max_left _ _) hh hp

/-- On a tail event the powered hinge is dominated by a sum of one-coordinate
tail powers; each summand is integrated against an actual gamma marginal. -/
theorem block_weighted_tail {ι : Type*} [Fintype ι] [Nonempty ι] {m p D : ℝ} {q y : ι → ℝ}
    (hm : 0 < m) (hq : ∀ i, 0 < q i) (hp : 0 ≤ p) (hmp : 8*p ≤ m) (hD : 1 ≤ D) :
    let T := {z : ι → ℝ | ∃ i, D ≤ z i}
    (∫⁻ z in T, ENNReal.ofReal (penalty p y z) ∂blockLaw m q (fun _ => m/2)) ≤
      ENNReal.ofReal ((sqrt (∑ j, y j^2))^p) *
        ∑ i, ENNReal.ofReal (exp (m*(q i*log 2/2 - D/8))) := by
  classical
  let A := ENNReal.ofReal ((sqrt (∑ j, y j^2))^p)
  let T := {z : ι → ℝ | ∃ i, D ≤ z i}
  let μi := fun i => gammaMeasure (m*q i/2) (m/2)
  let μ := Measure.pi μi
  let _ : ∀ i, IsProbabilityMeasure (μi i) := fun i => isProbabilityMeasure_gammaMeasure
    (div_pos (mul_pos hm (hq i)) (by norm_num)) (div_pos hm (by norm_num))
  have hT : MeasurableSet T := by
    have he : T = ⋃ i, {z : ι → ℝ | D ≤ z i} := by ext; simp [T]
    rw [he]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (measurable_pi_apply i))
  have hpoint : T.indicator (fun z => ENNReal.ofReal (penalty p y z)) ≤
      fun z => A * ∑ i, tailPower p D (z i) := by
    intro z
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      obtain ⟨i, _, hmz⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
      obtain ⟨j, hj⟩ := hz
      have hDi := hj.trans (hmz j (Finset.mem_univ j))
      have he := max_penalty (y := y) hp (fun j => hmz j (Finset.mem_univ j)) (hD.trans hDi)
      have he' := ENNReal.ofReal_le_ofReal he
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sqrt_nonneg _) _)] at he'
      apply he'.trans
      apply mul_le_mul_of_nonneg_left _ bot_le
      have hle := Finset.single_le_sum (s := Finset.univ)
        (fun j _ => show 0 ≤ tailPower p D (z j) from bot_le) (Finset.mem_univ i)
      simpa only [tailPower, indicator_of_mem (show z i ∈ Ici D from hDi)] using hle
    · simp [indicator_of_notMem hz]
  have hmeas i : Measurable (fun z : ι → ℝ => tailPower p D (z i)) :=
    (tailPower_measurable p D).comp (measurable_pi_apply i)
  change (∫⁻ z in T, ENNReal.ofReal (penalty p y z) ∂μ) ≤ _
  rw [← lintegral_indicator hT]
  calc
    _ ≤ ∫⁻ z, A * ∑ i, tailPower p D (z i) ∂μ := lintegral_mono hpoint
    _ = A * ∑ i, ∫⁻ x, tailPower p D x ∂μi i := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => hmeas i)),
        lintegral_finsetSum _ (fun i _ => hmeas i)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact (measurePreserving_eval μi i).lintegral_comp (tailPower_measurable _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun i _ => gamma_weighted_tail hm (hq i) hp hmp hD)) bot_le


/-- A positive multiplicative budget whose normalized logarithm tends to b
kills every term with a strictly larger negative exponential rate. -/
theorem budget_kills_exponent {B : ℕ → ℝ} {b d : ℝ} {u : ℕ → ℝ≥0∞} {C : ℝ}
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hrate : Tendsto (fun n : ℕ => log (B n)/(n:ℝ)) atTop (𝓝 b)) (hd : b < d)
    (hu : ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal C * ENNReal.ofReal (exp (-(n:ℝ)*d))) :
    Tendsto (fun n => ENNReal.ofReal (B n) * u n) atTop (𝓝 0) := by
  let t := (b+d)/2
  have hbt : b < t := by dsimp [t]; linarith
  have htd : t < d := by dsimp [t]; linarith
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdec : Tendsto (fun n : ℕ => ENNReal.ofReal (exp ((n:ℝ)*(t-d)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_exp_atBot.comp (hn.atTop_mul_const_of_neg (sub_neg.mpr htd)))
  have hconst := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hdec (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hconst)
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [hu, hB, hrate.eventually_lt_const hbt, hn.eventually_gt_atTop 0] with n hnu hBn ht' hn'
  have hbound : B n ≤ exp ((n:ℝ)*t) := by
    rw [← Real.exp_log hBn]
    exact exp_le_exp.mpr (by linarith [(div_lt_iff₀ hn').mp ht'])
  calc
    _ ≤ ENNReal.ofReal (exp ((n:ℝ)*t)) * (ENNReal.ofReal C * ENNReal.ofReal (exp (-(n:ℝ)*d))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hbound) hnu
    _ = _ := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add]
      congr 3
      ring

/-- After some fixed coordinate cutoff, even the budget-weighted integral
of the powered hinge vanishes. This controls the unbounded Gaussian tail. -/
theorem scaled_tail_vanishes {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ → ι → ℝ}
    {B : ℕ → ℝ} {b p : ℝ} {θ : ι → ℝ} (y : ι → ℝ)
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hp : 0 ≤ p) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hrate : Tendsto (fun n : ℕ => log (B n)/(n:ℝ)) atTop (𝓝 b)) :
    ∃ D : ℝ, 1 ≤ D ∧ Tendsto (fun n : ℕ => ENNReal.ofReal (B n) *
      ∫⁻ z in {z : ι → ℝ | ∃ i, D ≤ z i}, ENNReal.ofReal (penalty p y z)
        ∂blockLaw n (q n) (fun _ => (n:ℝ)/2)) atTop (𝓝 0) := by
  let Q := 1 + ∑ i, θ i
  have hQi i : θ i < Q := by
    have hh := Finset.single_le_sum (s := Finset.univ) (fun j _ => (hθ j).le) (Finset.mem_univ i)
    dsimp [Q]; linarith
  let D := max 1 (8*(b+1+Q*log 2/2))
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D,hD,?_⟩
  let A := (sqrt (∑ j, y j^2))^p
  apply budget_kills_exponent (C := A * Fintype.card ι) hB hrate (show b < b+1 by linarith)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hqs : ∀ᶠ n in atTop, ∀ i, 0 < q n i ∧ q n i < Q := eventually_all.mpr
    (fun i => ((hq i).eventually_const_lt (hθ i)).and ((hq i).eventually_lt_const (hQi i)))
  filter_upwards [hqs, hn.eventually_gt_atTop (8*p), hn.eventually_gt_atTop 0] with n hqn hmp hm
  have hsum : (∑ i, ENNReal.ofReal (exp ((n:ℝ)*(q n i*log 2/2-D/8)))) ≤
      (Fintype.card ι:ℝ≥0∞)*ENNReal.ofReal (exp (-(n:ℝ)*(b+1))) := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => ENNReal.ofReal (exp (-(n:ℝ)*(b+1)))) ?_)
    · simp [nsmul_eq_mul]
    · intro i _
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hbound : q n i * log 2 / 2 - D/8 ≤ -(b+1) := by
        have hD' : 8*(b+1+Q*log 2/2) ≤ D := le_max_right _ _
        nlinarith [mul_le_mul_of_nonneg_right (hqn i).2.le (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
      nlinarith [mul_le_mul_of_nonneg_left hbound hm.le]
  apply (block_weighted_tail (y := y) hm (fun i => (hqn i).1) hp hmp.le hD).trans
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sqrt_nonneg _) _), ENNReal.ofReal_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum bot_le


/-- The violating closed set for a strict contraction of a feasible scale
has rate at least d for some d>b. Compact sublevels supply the gap. -/
theorem contracted_rate_gap {ι : Type*} [Fintype ι] {θ y : ι → ℝ} {lam b : ℝ}
    (hθ : ∀ i, 0 < θ i) (hy : Feasible (gaussianSet θ b) y) (hlam : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ d > b, ∀ z, (∀ i, 0 < z i) → 1 ≤ energy z (fun i => lam*y i) → d ≤ gaussianRate θ z := by
  let F := {z : ι → ℝ | 1 ≤ energy z (fun i => lam*y i)}
  have hF : IsClosed F := by
    apply isClosed_le continuous_const
    unfold energy
    fun_prop
  have hbad (z : ι → ℝ) (h : z ∈ gaussianSet θ b) : z ∉ F := by
    have he : energy z (fun i => lam*y i) = lam^2 * energy z y := by
      unfold energy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hu := mul_le_mul_of_nonneg_left (hy.2 z h) (sq_nonneg lam)
    have hv : lam^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hlam1) (by linarith : 0<1+lam)]
    intro hz
    change 1 ≤ energy z (fun i => lam*y i) at hz
    linarith
  let K := gaussianSet θ (b+1) ∩ F
  have hk : IsCompact K := (gaussianSet_compact hθ).inter_right hF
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

/-- Full recovery estimate for an arbitrary fixed real power p>0. The exact
unbounded Gaussian penalty of every strictly contracted feasible block
scale tends to zero after multiplication by the exponential budget. -/
theorem contracted_penalty_vanishes {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ → ι → ℝ}
    {θ y : ι → ℝ} {lam b p : ℝ} {B : ℕ → ℝ}
    (hθ : ∀ i, 0 < θ i) (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i)))
    (hy : Feasible (gaussianSet θ b) y) (hlam : 0 ≤ lam) (hlam1 : lam < 1) (hp : 0 < p)
    (hB : ∀ᶠ n in atTop, 0 < B n) (hrate : Tendsto (fun n : ℕ => log (B n)/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (B n) *
      ∫⁻ z, ENNReal.ofReal (penalty p (fun i => lam*y i) z)
        ∂blockLaw n (q n) (fun _ => (n:ℝ)/2)) atTop (𝓝 0) := by
  classical
  let x := fun i => lam*y i
  let F := {z : ι → ℝ | 1 ≤ energy z x}
  let μ := fun n : ℕ => blockLaw n (q n) (fun _ => (n:ℝ)/2)
  have hF : IsClosed F := by
    apply isClosed_le continuous_const
    unfold energy
    fun_prop
  obtain ⟨D,hD,htail⟩ := scaled_tail_vanishes x hθ hq hp.le hB hrate
  let T := {z : ι → ℝ | ∃ i, D ≤ z i}
  have hT : MeasurableSet T := by
    have he : T = ⋃ i, {z : ι → ℝ | D ≤ z i} := by ext; simp [T]
    rw [he]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (measurable_pi_apply i))
  let A := ∑ i, x i^2
  let C := (sqrt (D*A))^p
  have hbnd (z : ι → ℝ) (hs : z ∉ T) : penalty p x z ≤ C := by
    have hE : energy z x ≤ D*A := by
      unfold energy A
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (le_of_not_ge (fun h => hs ⟨j,h⟩)) (sq_nonneg _))
    apply Real.rpow_le_rpow (le_max_left _ _) _ hp.le
    exact max_le (sqrt_nonneg _) (by linarith [sqrt_le_sqrt hE])
  have hzero (z : ι → ℝ) (hz : z ∉ F) : penalty p x z = 0 := by
    have he : energy z x < 1 := lt_of_not_ge hz
    unfold penalty
    rw [max_eq_left (sub_nonpos.mpr (sqrt_le_one.mpr he.le)), Real.zero_rpow hp.ne']
  let g := fun z => ENNReal.ofReal (penalty p x z)
  have hpt : g ≤ fun z => F.indicator (fun _ => ENNReal.ofReal C) z + T.indicator g z := by
    intro z
    change g z ≤ F.indicator (fun _ => ENNReal.ofReal C) z + T.indicator g z
    by_cases ht : z ∈ T
    · simp only [indicator_of_mem ht]; exact le_add_self
    · rw [indicator_of_notMem ht, add_zero]
      by_cases hf : z ∈ F
      · rw [indicator_of_mem hf]; exact ENNReal.ofReal_le_ofReal (hbnd z ht)
      · simp [g, hzero z hf]
  have hsplit n : (∫⁻ z, g z ∂μ n) ≤ ENNReal.ofReal C * μ n F + ∫⁻ z in T, g z ∂μ n := by
    apply (lintegral_mono hpt).trans
    rw [lintegral_add_left (measurable_const.indicator hF.measurableSet), lintegral_indicator hF.measurableSet,
      setLIntegral_const, lintegral_indicator hT]
  obtain ⟨d,hd,hsep⟩ := contracted_rate_gap hθ hy hlam hlam1
  let c := (b+d)/2
  have hbc : b<c := by dsimp [c]; linarith
  have hcd : c<d := by dsimp [c]; linarith
  have hprob := closed_upper hθ hq hF hcd (fun z hf hz => hsep z hz hf)
  have hbounded : Tendsto (fun n => ENNReal.ofReal (B n) * (ENNReal.ofReal C * μ n F)) atTop (𝓝 0) :=
    budget_kills_exponent hB hrate hbc (hprob.mono (fun _ hh => mul_le_mul_of_nonneg_left hh bot_le))
  have htotal : Tendsto (fun n => ENNReal.ofReal (B n) * (ENNReal.ofReal C * μ n F) +
      ENNReal.ofReal (B n) * ∫⁻ z in T, g z ∂μ n) atTop (𝓝 0) := by
    simpa only [add_zero] using hbounded.add htail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds htotal (Eventually.of_forall (fun _ => bot_le))
  apply Eventually.of_forall
  intro n
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (hsplit n) (show 0 ≤ ENNReal.ofReal (B n) from bot_le)

end MuonOutlier.GaussianRecovery
