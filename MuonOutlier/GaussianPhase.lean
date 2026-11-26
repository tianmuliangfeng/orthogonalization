import MuonOutlier.GaussianOptimum

/-! Gaussian primal and dual limits, radial solution, KKT formula, and
strict comparison with the common-scale ray, as in Theorem G.1. -/
namespace MuonOutlier.GaussianPhase
open Set Real MeasureTheory Filter
open scoped Topology BigOperators ENNReal
open MuonOutlier.BlockDual MuonOutlier.GaussianOptimum MuonOutlier.GaussianRecovery
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The radial equation has exactly one root on the increasing branch
including the root h=1 at zero budget. -/
theorem radial_root {b : ℝ} (hb : 0 ≤ b) : ∃! h, 1 ≤ h ∧ radialRate h = b := by
  let M := 4*b+4
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hl := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 2))
  rw [Real.log_div hp.ne' (by norm_num : (2:ℝ) ≠ 0)] at hl
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hhi : b ≤ radialRate M := by unfold radialRate; dsimp [M] at *; linarith
  have hcont : ContinuousOn radialRate (Icc 1 M) := by
    unfold radialRate
    exact ((continuousOn_id.sub continuousOn_const).sub
      (continuousOn_id.log (fun h hh => (zero_lt_one.trans_le hh.1).ne'))).div_const _
  have hlo : radialRate 1 ≤ b := by simpa [radialRate] using hb
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc hM hcont (show b ∈ Icc (radialRate 1) (radialRate M) from ⟨hlo,hhi⟩)
  refine ⟨h,⟨hh.1,he⟩,?_⟩
  intro k hk
  rcases lt_trichotomy k h with hlt | heq | hgt
  · exact False.elim ((radialRate_strict hk.1 hlt).ne (hk.2.trans he.symm))
  · exact heq
  · exact False.elim ((radialRate_strict hh.1 hgt).ne (he.trans hk.2.symm))

/-- The two descriptions of constant-scale competitors agree exactly,
including their gains because the block masses sum to one. -/
theorem common_gain_image {s : ι → ℝ} (hs : ∑ i, s i = 1) (K : Set (ι → ℝ)) :
    gain s '' (common ∩ {x | Feasible K x}) = {t : ℝ | Feasible K (fun _ => t)} := by
  classical
  ext t
  constructor
  · rintro ⟨x,⟨hx,hf⟩,rfl⟩
    let i : ι := Classical.choice (inferInstance : Nonempty ι)
    have he : x = fun _ => x i := funext (fun j => hx j i)
    have hg : gain s x = x i := by
      unfold gain; simp only [fun j => hx j i, ← Finset.sum_mul,hs,one_mul]
    rw [mem_ofPred_eq,hg,← he]
    exact hf
  · intro ht
    exact ⟨fun _ => t, ⟨fun _ _ => rfl,ht⟩, by simp [gain, ← Finset.sum_mul,hs]⟩

/-- The full finite-width common-scale G.1 limit and convergence of
each near-maximizing common-scale update to the radial solution. -/
theorem polar_limit (P : Regime ι) (hs : ∑ i, P.s i = 1) (hθ : ∑ i, P.theta i = 1)
    {h : ℝ} (hh : 1 ≤ h) (hr : radialRate h = P.b) :
    Tendsto (optimum P common) atTop (𝓝 (sqrt (1/h))) ∧
    ∀ x : ℕ → ι → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
      (∀ᶠ n in atTop, x n ∈ allowed common) →
      (∀ᶠ n in atTop, optimum P common n-err n ≤ score P.p P.q P.sN P.B n (x n)) →
      Tendsto x atTop (𝓝 (fun _ => sqrt (1/h))) := by
  have hm : IsGreatest (gain P.s '' (common ∩ {x | Feasible (gaussianSet P.theta P.b) x})) (sqrt (1/h)) := by
    rw [common_gain_image hs, ← hr]
    exact gaussian_common_optimum P.fractions_pos hθ hh
  have hcon : ∀ y ∈ common (ι := ι), ∀ a ∈ Ioo (0:ℝ) 1, (fun j => a*y j) ∈ common :=
    fun y hy a _ i j => congrArg (a * ·) (hy i j)
  have h0 : (fun _ : ι => (0:ℝ)) ∈ common := fun _ _ => rfl
  refine ⟨optimum_converges P common_closed h0 hcon hm,?_⟩
  intro x err he ha hn
  apply near_converges_of_unique P common_closed h0 hcon _ he ha hn
  intro z hz _ hmax
  have heq := hmax.unique hm
  funext i
  have hg : gain P.s z = z i := by
    unfold gain; simp only [fun j => hz j i, ← Finset.sum_mul,hs,one_mul]
  exact hg.symm.trans heq

/-- Complete G.1 conclusions for the two finite-width block objectives. -/
structure Limit (P : Regime ι) (h : ℝ) (u : ι → ℝ) : Prop where
  radial : 1 ≤ h ∧ radialRate h = P.b
  radial_unique : ∀ k, 1 ≤ k → radialRate k = P.b → k = h
  dual_mem : u ∈ gaussianSet P.theta P.b
  dual_min : IsLeast ((fun z => sqrt (dualSq P.s z)) '' gaussianSet P.theta P.b) (sqrt (dualSq P.s u))
  dual_unique : ∀ w ∈ gaussianSet P.theta P.b, IsMinOn (fun z => sqrt (dualSq P.s z)) (gaussianSet P.theta P.b) w → w = u
  zero_budget : P.b = 0 → u = P.theta
  positive_budget : 0 < P.b → ∃! α : ℝ, 0 < α ∧ gaussianRate P.theta u = P.b ∧ u = kktRoot P.theta P.s α
  feasible : Feasible (gaussianSet P.theta P.b) (fun i => P.s i/(u i*sqrt (dualSq P.s u)))
  gain_eq : gain P.s (fun i => P.s i/(u i*sqrt (dualSq P.s u))) = sqrt (dualSq P.s u)
  primal_max : IsGreatest (gain P.s '' {y | Feasible (gaussianSet P.theta P.b) y}) (sqrt (dualSq P.s u))
  free_limit : Tendsto (optimum P univ) atTop (𝓝 (sqrt (dualSq P.s u)))
  polar_limit : Tendsto (optimum P common) atTop (𝓝 (sqrt (1/h)))
  flat : P.s = P.theta → sqrt (dualSq P.s u) = sqrt (1/h)
  strict : P.s ≠ P.theta → sqrt (1/h) < sqrt (dualSq P.s u)
  free_scales : ∀ x : ℕ → ι → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
    (∀ᶠ n in atTop, ∀ i, 0 ≤ x n i) →
    (∀ᶠ n in atTop, optimum P univ n-err n ≤ score P.p P.q P.sN P.B n (x n)) →
    Tendsto x atTop (𝓝 (fun i => P.s i/(u i*sqrt (dualSq P.s u))))
  polar_scales : ∀ x : ℕ → ι → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
    (∀ᶠ n in atTop, x n ∈ allowed common) →
    (∀ᶠ n in atTop, optimum P common n-err n ≤ score P.p P.q P.sN P.B n (x n)) →
    Tendsto x atTop (𝓝 (fun _ => sqrt (1/h)))

theorem gaussian_block_phase (P : Regime ι) (hθ : ∑ i, P.theta i = 1) :
    ∃ h u, Limit P h u := by
  have hs : ∑ i, P.s i = 1 := by
    have hlim := tendsto_finsetSum Finset.univ (fun i _ => P.masses_limit i)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (P.masses.mono (fun _ hm => hm.2.symm)))
  obtain ⟨h,⟨hh,hr⟩,huniq⟩ := radial_root P.rate_nonneg
  obtain ⟨u,hu,hl,hf,hg,hm,ht,hnear⟩ := gaussian_block_gain_and_scales P
  obtain ⟨hpol,hpn⟩ := polar_limit P hs hθ hh hr
  have hmin {w : ι → ℝ} (h : IsMinOn (fun z => sqrt (dualSq P.s z)) (gaussianSet P.theta P.b) w) :
      IsMinOn (dualSq P.s) (gaussianSet P.theta P.b) w := by
    apply isMinOn_iff.mpr
    intro z hz
    have hpos : 0 ≤ dualSq P.s z := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hz.1 i).le)
    exact (Real.sqrt_le_sqrt_iff hpos).mp (isMinOn_iff.mp h z hz)
  have huMin : IsMinOn (dualSq P.s) (gaussianSet P.theta P.b) u :=
    hmin (isMinOn_iff.mpr (fun z hz => hl.2 ⟨_,hz,rfl⟩))
  refine ⟨h,u,⟨⟨hh,hr⟩,fun k hk he => huniq k ⟨hk,he⟩,hu,hl,fun w hw hwmin =>
    unique_dual_minimizer P.masses_pos (gaussianSet_convex P.fractions_pos) (fun _ h => h.1) hw hu (hmin hwmin) huMin,
    ?_,?_,hf,hg,hm,ht,hpol,?_,?_,hnear,hpn⟩⟩
  · intro hb
    rw [hb,gaussian_zero_budget P.fractions_pos] at hu
    exact mem_singleton_iff.mp hu
  · intro hb
    obtain ⟨α,⟨hα,hbnd,_,_,honly⟩,_⟩ := gaussian_kkt P.fractions_pos P.masses_pos hb
    have heq := honly u hu huMin
    refine ⟨α,⟨hα,heq ▸ hbnd,heq⟩,?_⟩
    intro a ha
    obtain ⟨a₀,_,hparam⟩ := kkt_parameter_existsUnique P.fractions_pos P.masses_pos hb
    have H := hparam a ⟨ha.1,ha.2.2 ▸ ha.2.1⟩
    exact H.trans (hparam α ⟨hα,hbnd⟩).symm
  · intro heq
    have H := gaussian_flat_optimum P.fractions_pos hθ hh
    rw [hr] at H
    have hmax := hm
    rw [heq] at hmax
    simpa only [heq] using hmax.unique H
  · intro hne
    obtain ⟨z,_,_,_,_,hm',_,hstrict⟩ := gaussian_optimum_strict P.masses_pos hs P.fractions_pos hθ hh hne
    rw [hr] at hm'
    exact (hm'.unique hm) ▸ hstrict

omit [Nonempty ι] in
/-- Gaussian finite-width objective in ordinary real expectation notation. -/
theorem score_eq_expectation {q sN : ℕ → ι → ℝ} {B : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (n : ℕ) (hB : 0 ≤ B n) (x : ι → ℝ) :
    score p q sN B n x = gain (sN n) x - B n *
      ∫ z, penalty p x z ∂BlockProbability.blockLaw n (q n) (fun _ => (n:ℝ)/2) := by
  have hm : Continuous (penalty p x) := by unfold penalty energy; fun_prop (disch := positivity)
  have hn : 0 ≤ᵐ[BlockProbability.blockLaw n (q n) (fun _ => (n:ℝ)/2)] penalty p x :=
    Eventually.of_forall (fun _ => Real.rpow_nonneg (le_max_left _ _) _)
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,score,GaussianNear.scaledCost,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hB]

end MuonOutlier.GaussianPhase
