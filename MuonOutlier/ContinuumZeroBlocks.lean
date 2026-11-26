import MuonOutlier.ContinuumMatrix

/-! Finite block approximations with vanishing block masses. -/
namespace MuonOutlier.ContinuumZero
open MeasureTheory Filter Set Real DyadicSpectrum BlockDual SpectralMatrixLimit ContinuumGaussian
open scoped Topology BigOperators ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem duality_nonnegative [Nonempty ι] {s : ι → ℝ} {K : Set (ι → ℝ)}
    (hs : ∀ i, 0 ≤ s i) (hspos : ∃ i, 0 < s i) (hcpt : IsCompact K) (hne : K.Nonempty)
    (hc : Convex ℝ K) (hpos : ∀ z ∈ K, ∀ i, 0 < z i) :
    ∃ u ∈ K, let v := Real.sqrt (dualSq s u)
              let x := fun i => s i / (u i * v)
              IsLeast ((fun z => Real.sqrt (dualSq s z)) '' K) v ∧
                Feasible K x ∧ gain s x = v ∧
                IsGreatest (gain s '' {y | Feasible K y}) v ∧
                ∀ y, Feasible K y → gain s y = v → y = x := by
  have hcont : ContinuousOn (dualSq s) K := by
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.div continuousOn_const (continuous_apply i).continuousOn
    exact fun z hz => (hpos z hz i).ne'
  obtain ⟨u, hu, hm⟩ := hcpt.exists_isMinOn hne hcont
  refine ⟨u, hu, ?_⟩
  dsimp only
  obtain ⟨i, hi⟩ := hspos
  have hF : 0 < dualSq s u :=
    (div_pos (sq_pos_of_pos hi) (hpos u hu i)).trans_le
      (Finset.single_le_sum (f := fun j => s j ^ 2 / u j)
        (fun j _ => div_nonneg (sq_nonneg _) (hpos u hu j).le) (Finset.mem_univ i))
  obtain ⟨hf, hg, ho⟩ := optimal_scales_of_support hu (hpos u hu) hs
    (Real.sqrt_pos.2 hF) (Real.sq_sqrt hF.le) (support_of_minimum hc hpos hu hm)
  refine ⟨⟨⟨u, hu, rfl⟩, ?_⟩, hf, hg, ⟨⟨_, hf, hg⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Real.sqrt_le_sqrt ((isMinOn_iff.mp hm) z hz)
  · rintro _ ⟨y, hy, rfl⟩
    exact (ho y hy).1
  · exact fun y hy => (ho y hy).2


theorem angular_optimum_nonnegative [Nonempty ι] {s θ : ι → ℝ} {b : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hssum : ∑ i, s i = 1)
    (hθ : ∀ i, 0 < θ i) (htsum : ∑ i, θ i = 1) (hb : 0 ≤ b) :
    ∃ u ∈ angularSet θ b, let v := Real.sqrt (dualSq s u)
        let x := fun i => s i / (u i * v)
        IsLeast ((fun w => Real.sqrt (dualSq s w)) '' angularSet θ b) v ∧
          Feasible (angularSet θ b) x ∧ gain s x = v ∧
          IsGreatest (gain s '' {y | Feasible (angularSet θ b) y}) v ∧
          (∀ y, Feasible (angularSet θ b) y → gain s y = v → y = x) ∧
          (v = 1 ↔ s ∈ angularSet θ b) := by
  obtain ⟨hc, hconv⟩ := angularSet_compact_convex (b := b) hθ htsum
  have ht : θ ∈ angularSet θ b :=
    ⟨hθ, htsum, ((angularRate_zero_iff hθ hθ htsum htsum).2.mpr rfl).trans_le hb⟩
  have hsp : ∃ i, 0 < s i := by
    by_contra! hh
    have hz : ∑ i, s i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hh i) (hs i)
    linarith
  obtain ⟨u, hu, hl, hf, hg, hm, hunique⟩ :=
    duality_nonnegative hs hsp hc ⟨θ, ht⟩ hconv (fun _ hz => hz.1)
  refine ⟨u, hu, hl, hf, hg, hm, hunique, ?_⟩
  have hfloor := simplex_dual_floor hu.1 hssum hu.2.1
  have hpos : 0 ≤ dualSq s u := le_trans zero_le_one hfloor.1
  constructor
  · intro h
    have hsq := Real.sq_sqrt hpos
    rw [h] at hsq
    have heq := hfloor.2.mp (by linarith)
    simpa [heq] using hu
  · intro hsK
    have hle := hl.2 (show Real.sqrt (dualSq s s) ∈
        (fun w => Real.sqrt (dualSq s w)) '' angularSet θ b from ⟨s, hsK, rfl⟩)
    rw [(simplex_dual_floor hsK.1 hssum hssum).2.mpr rfl, Real.sqrt_one] at hle
    exact le_antisymm hle (by simpa using Real.sqrt_le_sqrt hfloor.1)

theorem mass_nonneg {a : ℝ→ℝ} (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x) (n : ℕ) (i : Fin (2^n)) :
    0 ≤ mass a n i := integral_nonneg_of_ae (ae_restrict_of_ae hn)

theorem sphere_free_mono_nonnegative {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0≤a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0≤b) :
    Monotone (fun n => angValue (weight n) (mass a n) b) := by
  have hs (n) : ∑ i, mass a n i = 1 := (integral_cells ha n).symm.trans hm
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨u,hu,hmin,_,_,hmax,_,_⟩ := angular_optimum_nonnegative (mass_nonneg hp n) (hs n) weight_pos (weight_sum n) hb
  obtain ⟨v,hv,_,_,_,hvmax,_,_⟩ := angular_optimum_nonnegative (mass_nonneg hp (n+1)) (hs _) weight_pos (weight_sum _) hb
  have hmemb : merge v ∈ angularSet (weight n) b := ⟨merge_pos hv.1,(merge_sum v).trans hv.2.1,
    (merge_angular_rate hv.1).trans hv.2.2⟩
  unfold angValue
  rw [hmax.csSup_eq,hvmax.csSup_eq]
  apply (hmin.2 ⟨merge v,hmemb,rfl⟩).trans
  apply sqrt_le_sqrt
  rw [←merge_mass ha n]
  exact merge_dual hv.1 _


theorem sphere_level_bounds_nonnegative {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (hp : ∀ᵐ x ∂unitLaw,0≤a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0≤b) (n : ℕ) :
    let v := angValue (weight n) (mass a n) b
    1≤v ∧ v≤sqrt (∫ x, (a x)^2 ∂unitLaw) ∧ (v=1 ↔ mass a n ∈ angularSet (weight n) b) := by
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hs : ∑ i, mass a n i=1 := (integral_cells ha n).symm.trans hm
  obtain ⟨u,hu,hmin,_,_,hmax,_,hthr⟩ := angular_optimum_nonnegative (mass_nonneg hp n) hs weight_pos (weight_sum n) hb
  dsimp only [angValue]
  rw [hmax.csSup_eq]
  refine ⟨by simpa using sqrt_le_sqrt (simplex_dual_floor hu.1 hs hu.2.1).1,?_,hthr⟩
  have hw : weight n ∈ angularSet (weight n) b := ⟨weight_pos,weight_sum n,
    ((angularRate_zero_iff weight_pos weight_pos (weight_sum n) (weight_sum n)).2.mpr rfl).trans_le hb⟩
  apply (hmin.2 ⟨weight n,hw,rfl⟩).trans
  apply sqrt_le_sqrt
  have hval := root_value ha n 0 le_rfl
  rw [kktRoot_zero weight_pos] at hval
  simp [profile] at hval
  rw [hval]
  have hpos : 0 ≤ ∫ x, (average a n x-a x)^2 ∂unitLaw := integral_nonneg fun _ => sq_nonneg _
  rw [square_decomposition h2 n] at hpos
  linarith

theorem sphere_level_converges {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw)
    (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x) (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n => angValue (weight n) (mass a n) b) atTop (𝓝 (sphereValue a b)) ∧
      (sphereValue a b = 1 ↔ ∀ n, mass a n ∈ angularSet (weight n) b) := by
  have hmono := sphere_free_mono_nonnegative (h2.integrable (by norm_num)) hn hm hb
  have hbound := sphere_level_bounds_nonnegative h2 hn hm hb
  have hbd : BddAbove (range (fun n => angValue (weight n) (mass a n) b)) :=
    ⟨_,by rintro _ ⟨n,rfl⟩;exact (hbound n).2.1⟩
  have hlim := tendsto_atTop_ciSup hmono hbd
  refine ⟨hlim, ?_⟩
  constructor
  · intro hh n
    apply (hbound n).2.2.mp
    exact le_antisymm ((hmono.ge_of_tendsto hlim n).trans_eq hh) (hbound n).1
  · intro hh
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ((hbound n).2.2.mpr (hh n)).symm)

end
end MuonOutlier.ContinuumZero
