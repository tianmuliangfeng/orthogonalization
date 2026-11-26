import MuonOutlier.DirectionalBlock
import MuonOutlier.AngularOptimumLimit

/-! Convergence of the finite block scores under a varying quadratic cost. -/
namespace MuonOutlier.DirectionalBlock
open Set Filter Real BlockDual GaussianOptimum
open scoped Topology BigOperators ENNReal
noncomputable section

variable {J : Type*} [Fintype J]

def charge (k x : J → ℝ) : ℝ := ∑ i, k i*x i^2/2
def blockValue (score : ℕ → (J → ℝ) → ℝ) (k : ℕ → J → ℝ)
    (D : Set (J → ℝ)) (n : ℕ) : ℝ :=
  sSup ((fun x => score n x - charge (k n) x) '' allowed D)

theorem objective_eq (s k x : J → ℝ) : objective s k x = gain s x - charge k x := by
  simp only [objective,gain,charge,Finset.sum_sub_distrib]

private theorem charge_tendsto {k : ℕ → J → ℝ} {x : ℕ → J → ℝ} {u y : J → ℝ}
    (hk : ∀ i, Tendsto (fun n => k n i) atTop (𝓝 (u i)))
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => charge (k n) (x n)) atTop (𝓝 (charge u y)) :=
  tendsto_finsetSum _ (fun i _ => ((hk i).mul ((tendsto_pi_nhds.mp hx i).pow 2)).div_const _)

private theorem charge_nonneg {k : J → ℝ} (hk : ∀ i, 0 ≤ k i) (x : J → ℝ) : 0 ≤ charge k x :=
  Finset.sum_nonneg (fun i _ => div_nonneg (mul_nonneg (hk i) (sq_nonneg _)) (by norm_num))

theorem maximum_exists {D K : Set (J → ℝ)} {θ : J → ℝ} (hD : IsClosed D)
    (h0 : (fun _ => 0) ∈ D) (hθ : ∀ i, 0 < θ i) (ht : θ ∈ K) (s k : J → ℝ) :
    ∃ v, IsGreatest (objective s k '' (D ∩ {x | Feasible K x})) v := by
  let A := D ∩ {x | Feasible K x}
  have hc : IsClosed A := by
    have he : A = D ∩ ((⋂ i, {x : J → ℝ | 0 ≤ x i}) ∩
        ⋂ z : K, {x | energy z x ≤ 1}) := by ext; simp [A,Feasible]
    rw [he]
    refine hD.inter ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_iInter (fun z => isClosed_le ?_ continuous_const)))
    unfold energy
    fun_prop
  have hA : IsCompact A := by
    apply (isCompact_Icc (a := (0 : J → ℝ)) (b := fun i => sqrt (1/θ i))).of_isClosed_subset hc
    intro x hx
    refine ⟨hx.2.1,?_⟩
    intro i
    have hi := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => mul_nonneg (hθ j).le (sq_nonneg (x j))) (Finset.mem_univ i)
    have h := hi.trans (hx.2.2 _ ht)
    have hl : x i^2 ≤ 1/θ i := (le_div_iff₀ (hθ i)).mpr (by linarith)
    simpa only [Real.sqrt_sq (hx.2.1 i)] using Real.sqrt_le_sqrt hl
  have hn : A.Nonempty := ⟨fun _ => 0,h0,fun _ => le_rfl,by simp [energy]⟩
  have hct : Continuous (objective s k) := by unfold objective; fun_prop
  obtain ⟨x,hx,hm⟩ := hA.exists_isMaxOn hn hct.continuousOn
  exact ⟨_,⟨⟨x,hx,rfl⟩,fun _ ⟨y,hy,he⟩ => he ▸ isMaxOn_iff.mp hm y hy⟩⟩

/-- The three inputs are proved for each radial law below. They express
coercivity, subsequential feasibility and recovery on strict contractions. -/
theorem perturbed_limit [Nonempty J] {s k : J → ℝ} {sN kN : ℕ → J → ℝ}
    {K D : Set (J → ℝ)} {v : ℝ} {cost : ℕ → (J → ℝ) → ℝ≥0∞}
    (hsN : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i)))
    (hmass : ∀ᶠ n in atTop, (∀ i, 0 ≤ sN n i) ∧ ∑ i, sN n i = 1)
    (hkN : ∀ i, Tendsto (fun n => kN n i) atTop (𝓝 (k i)))
    (hnn : ∀ᶠ n in atTop, ∀ i, 0 ≤ kN n i)
    (hfinite : ∀ᶠ n in atTop, ∀ x, cost n x ≠ ∞)
    (hbox : ∃ C > 0, ∀ᶠ n in atTop, ∀ x, (∀ i, 0 ≤ x i) →
      -1 ≤ gain (sN n) x - (cost n x).toReal → ∀ i, x i ≤ C)
    (hfeas : ∀ (w : ℕ → ℕ) (x : ℕ → J → ℝ) (z : J → ℝ) (C : ℝ),
      Tendsto w atTop atTop → Tendsto x atTop (𝓝 z) →
      (∀ᶠ n in atTop, ∀ i, 0 ≤ x n i) →
      (∀ᶠ n in atTop, cost (w n) (x n) ≤ ENNReal.ofReal C) → Feasible K z)
    (hrec : ∀ y, Feasible K y → ∀ a ∈ Ioo (0:ℝ) 1,
      Tendsto (fun n => gain (sN n) (fun i => a*y i) - (cost n (fun i => a*y i)).toReal)
        atTop (𝓝 (a * gain s y)))
    (hD : IsClosed D) (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D)
    (hv : IsGreatest (objective s k '' (D ∩ {y | Feasible K y})) v) :
    Tendsto (blockValue (fun n x => gain (sN n) x - (cost n x).toReal) kN D) atTop (𝓝 v) := by
  classical
  let f := fun n x => gain (sN n) x - (cost n x).toReal - charge (kN n) x
  change Tendsto (fun n => sSup (f n '' allowed D)) atTop (𝓝 v)
  obtain ⟨C,hC,hbound⟩ := hbox
  have hz : 0 ≤ v := by
    have h := hv.2 ⟨fun _ => 0,⟨h0,fun _ => le_rfl,by simp [energy]⟩,rfl⟩
    simpa [objective] using h
  have hbdd : ∀ᶠ n in atTop, BddAbove (f n '' allowed D) := by
    filter_upwards [hbound,hmass,hnn] with n hh hm hk
    refine ⟨C,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hc := charge_nonneg hk x
    by_cases h : -1 ≤ gain (sN n) x - (cost n x).toReal
    · have hle := gain_le_cap hm.1 hm.2 (hh x hx.2 h)
      dsimp [f]
      linarith [ENNReal.toReal_nonneg (a := cost n x)]
    · dsimp [f]; linarith
  apply tendsto_order.mpr
  constructor
  · intro c hcv
    obtain ⟨y,⟨hyD,hy⟩,hyv⟩ := hv.1
    have hct : ContinuousAt (fun a : ℝ => a*gain s y - charge k (fun i => a*y i)) 1 := by
      unfold charge; fun_prop
    have hnear : ∀ᶠ a in 𝓝[<] (1:ℝ), c < a*gain s y - charge k (fun i => a*y i) := by
      apply (continuousAt_const.eventually_lt hct ?_).filter_mono nhdsWithin_le_nhds
      simpa [← objective_eq,hyv] using hcv
    obtain ⟨a,ha,ha'⟩ := ((show ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and hnear).exists
    have hlim := (hrec y hy a ha).sub (charge_tendsto hkN (x := fun _ _ => _) (y := fun i => a*y i) tendsto_const_nhds)
    filter_upwards [hlim.eventually_const_lt ha', hbdd] with n h hn
    exact h.trans_le (le_csSup hn ⟨_,⟨hcon y hyD a ha, fun i => mul_nonneg ha.1.le (hy.1 i)⟩,rfl⟩)
  · intro c hvc
    by_contra hbad
    obtain ⟨w,hw,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
    let m := (v+c)/2
    have hm : v < m := by dsimp [m]; linarith
    have hm' : m < c := by dsimp [m]; linarith
    have hsel (n : ℕ) : ∃ x ∈ allowed D, m < f (w n) x := by
      have hx : (f (w n) '' allowed D).Nonempty := ⟨_,fun _ => 0,⟨h0,fun _ => le_rfl⟩,rfl⟩
      have hlt := hm'.trans_le (le_of_not_gt (hfail n))
      obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_lt_csSup hx hlt
      exact ⟨x,hx,h⟩
    choose x hx hmx using hsel
    have hpos : ∀ᶠ n in atTop, -1 ≤ gain (sN (w n)) (x n) - (cost (w n) (x n)).toReal := by
      filter_upwards [hw.tendsto_atTop.eventually hnn] with n hn
      have h := hmx n
      dsimp [f] at h
      linarith [charge_nonneg hn (x n)]
    have hboundx : ∀ᶠ n in atTop, x n ∈ Icc (0 : J → ℝ) (fun _ => C) := by
      filter_upwards [hpos, hw.tendsto_atTop.eventually hbound] with n hn hc
      exact ⟨(hx n).2,hc _ (hx n).2 hn⟩
    obtain ⟨z,_,u,hu,hzlim⟩ := isCompact_Icc.tendsto_subseq' hboundx.frequently
    have hwu := hw.tendsto_atTop.comp hu.tendsto_atTop
    have hc : ∀ᶠ n in atTop, cost (w (u n)) (x (u n)) ≤ ENNReal.ofReal (C+1) := by
      filter_upwards [hu.tendsto_atTop.eventually hpos,hu.tendsto_atTop.eventually hboundx,
        hwu.eventually hmass,hwu.eventually hfinite] with n hn hxC hm' hfin
      rw [← ENNReal.ofReal_toReal (show cost (w (u n)) (x (u n)) ≠ ∞ from hfin _)]
      apply ENNReal.ofReal_le_ofReal
      have hgain := gain_le_cap hm'.1 hm'.2 hxC.2
      change gain (sN (w (u n))) (x (u n)) ≤ C at hgain
      linarith
    have hzF := hfeas _ _ z _ hwu hzlim (Eventually.of_forall (fun n => (hx (u n)).2)) hc
    have hzD := hD.mem_of_tendsto hzlim (Eventually.of_forall fun n => (hx (u n)).1)
    have ht := (tendsto_finsetSum Finset.univ (fun i _ =>
      ((hsN i).comp hwu).mul (tendsto_pi_nhds.mp hzlim i))).sub
      (charge_tendsto (fun i => (hkN i).comp hwu) hzlim)
    have hle : m ≤ objective s k z := by
      rw [objective_eq]
      apply ge_of_tendsto ht
      apply Eventually.of_forall
      intro n
      have h := hmx (u n)
      dsimp [f,gain] at h
      change m ≤ (∑ i, sN (w (u n)) i * x (u n) i) - charge (kN (w (u n))) (x (u n))
      linarith [ENNReal.toReal_nonneg (a := cost (w (u n)) (x (u n)))]
    exact (not_le_of_gt hm) (hle.trans (hv.2 ⟨z,⟨hzD,hzF⟩,rfl⟩))


theorem angular_block_limit [Nonempty J] (P : AngularOptimum.Regime J)
    {kN : ℕ → J → ℝ} {k : J → ℝ} (hkN : ∀ i, Tendsto (fun n => kN n i) atTop (𝓝 (k i)))
    (hnn : ∀ᶠ n in atTop, ∀ i, 0 ≤ kN n i)
    {D : Set (J → ℝ)} (hD : IsClosed D) (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D) {v : ℝ}
    (hv : IsGreatest (objective P.s k '' (D ∩ {x | Feasible (angularSet P.theta P.b) x})) v) :
    Tendsto (blockValue (AngularOptimum.score P.p P.q P.sN P.B) kN D) atTop (𝓝 v) := by
  have hp := zero_lt_one.trans_le P.power
  apply perturbed_limit (cost := AngularOptimum.scaledCost P.p P.q P.B) P.masses_limit P.masses hkN hnn
    (AngularOptimum.eventually_cost_finite P.p P.B hp P.fractions_pos P.fractions_limit)
    (AngularOptimum.uniform_coercivity P.power P.fractions_pos P.total_fractions P.fractions_limit P.masses P.budget_growth)
    _ _ hD h0 hcon hv
  · intro w x z C hw hx hx0 hcost
    exact AngularOptimum.subsequential_feasibility P.fractions_pos P.total_fractions P.fractions_limit hw hx hx0 hp
      P.rate_nonneg P.budget_growth P.budget_rate hcost
  · intro y hy a ha
    exact AngularOptimum.contracted_score_limit P hy ha

theorem gaussian_block_limit [Nonempty J] (P : GaussianOptimum.Regime J)
    {kN : ℕ → J → ℝ} {k : J → ℝ} (hkN : ∀ i, Tendsto (fun n => kN n i) atTop (𝓝 (k i)))
    (hnn : ∀ᶠ n in atTop, ∀ i, 0 ≤ kN n i)
    {D : Set (J → ℝ)} (hD : IsClosed D) (h0 : (fun _ => 0) ∈ D)
    (hcon : ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D) {v : ℝ}
    (hv : IsGreatest (objective P.s k '' (D ∩ {x | Feasible (gaussianSet P.theta P.b) x})) v) :
    Tendsto (blockValue (GaussianOptimum.score P.p P.q P.sN P.B) kN D) atTop (𝓝 v) := by
  have hp := zero_lt_one.trans_le P.power
  apply perturbed_limit (cost := GaussianNear.scaledCost P.p P.q P.B) P.masses_limit P.masses hkN hnn
    (GaussianOptimum.eventually_cost_finite P.p P.B hp P.fractions_pos P.fractions_limit)
    (GaussianOptimum.uniform_coercivity P.power P.fractions_pos P.fractions_limit P.masses P.budget_growth)
    _ _ hD h0 hcon hv
  · intro w x z C hw hx hx0 hcost
    exact GaussianNear.subsequential_feasibility P.fractions_pos P.fractions_limit hw hx hx0 hp
      P.rate_nonneg P.budget_growth P.budget_rate hcost
  · intro y hy a ha
    exact GaussianOptimum.contracted_score_limit P hy ha

end
end MuonOutlier.DirectionalBlock
