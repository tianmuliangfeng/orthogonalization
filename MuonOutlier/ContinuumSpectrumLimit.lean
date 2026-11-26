import MuonOutlier.DyadicRefinement
import MuonOutlier.ContinuumGaussianStrict
/-! The limiting spherical threshold and Gaussian strictness for the
dyadic spectral gains, and the two-parameter width approximation. -/
namespace MuonOutlier.DyadicSpectrum
open MeasureTheory Set Filter Real BlockDual SpectralMatrixLimit ContinuumGaussian
open scoped BigOperators Topology ENNReal
noncomputable section

def sphereValue (a : ℝ → ℝ) (b : ℝ) := ⨆ n, angValue (weight n) (mass a n) b

def gaussianValue {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw,0<a x)
    (hm : ∫ x, a x ∂unitLaw = 1) (b : ℝ) :=
  if hb : 0<b then
    let q := multiplier unitLaw ha hp hm hb
    sqrt (∫ x, (a x)^2/profile (q^2) (a x) ∂unitLaw)
  else sqrt (∫ x, (a x)^2 ∂unitLaw)

theorem sphere_level_bounds {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (hp : ∀ᵐ x ∂unitLaw,0<a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0≤b) (n : ℕ) :
    let v := angValue (weight n) (mass a n) b
    1≤v ∧ v≤sqrt (∫ x, (a x)^2 ∂unitLaw) ∧ (v=1 ↔ angularRate (weight n) (mass a n) ≤ b) := by
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hs : ∑ i, mass a n i=1 := (integral_cells ha n).symm.trans hm
  obtain ⟨u,hu,hmin,_,_,hmax,_,hthr⟩ := angular_optimum (@mass_pos a ha hp n) hs weight_pos (weight_sum n) hb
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

theorem sphere_level_limit {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (hp : ∀ᵐ x ∂unitLaw,0<a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0≤b) :
    Tendsto (fun n => angValue (weight n) (mass a n) b) atTop (𝓝 (sphereValue a b)) ∧
    (sphereValue a b = 1 ↔ entropy a ≤ ENNReal.ofReal b) := by
  have ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hmon := sphere_free_mono ha hp hm hb
  have hbd : BddAbove (range (fun n => angValue (weight n) (mass a n) b)) :=
    ⟨_,by rintro _ ⟨n,rfl⟩;exact (sphere_level_bounds h2 hp hm hb n).2.1⟩
  have hlim := tendsto_atTop_ciSup hmon hbd
  refine ⟨hlim,?_⟩
  rw [← (entropy_limit ha hp).1,iSup_le_iff]
  constructor
  · intro he n
    rw [←angular_entropy ha hp hm n,ENNReal.ofReal_le_ofReal_iff hb]
    apply (sphere_level_bounds h2 hp hm hb n).2.2.mp
    exact le_antisymm ((hmon.ge_of_tendsto hlim n).trans_eq he) (sphere_level_bounds h2 hp hm hb n).1
  · intro h
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr
    intro n
    apply Eq.symm
    apply (sphere_level_bounds h2 hp hm hb n).2.2.mpr
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp ((angular_entropy ha hp hm n).trans_le (h n))

theorem gaussian_level_limit {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (hp : ∀ᵐ x ∂unitLaw,0<a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0≤b) :
    let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    Tendsto (fun n => LargeBudget.free (@weight_pos n) (@mass_pos a ha hp n) b) atTop
      (𝓝 (gaussianValue ha hp hm b)) ∧
    LargeBudget.polar b ≤ gaussianValue ha hp hm b ∧
    (LargeBudget.polar b < gaussianValue ha hp hm b ↔ ¬ a =ᵐ[unitLaw] fun _ => 1) := by
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  rcases hb.eq_or_lt with hb | hb
  · subst b
    have hh : LargeBudget.height 0=1 := (GaussianPhase.radial_root (b:=0) le_rfl).unique
      (LargeBudget.height_spec le_rfl) ⟨le_rfl,by simp [radialRate]⟩
    have h := zero_budget_strict unitLaw ha h2.integrable_sq hm
    simp only [gaussianValue,lt_irrefl,dite_false,LargeBudget.polar,hh,div_one,sqrt_one]
    refine ⟨block_free_zero h2 hp,h.1,?_⟩
    exact ⟨fun hlt he => hlt.ne' (h.2.mpr he),fun hne => lt_of_le_of_ne h.1
      (fun he => hne (h.2.mp he.symm))⟩
  · have hq := multiplier_spec unitLaw ha hp hm hb
    have hh := LargeBudget.height_spec hb.le
    have h := positive_budget_strict unitLaw ha hp hm hq.1 hq.2 hh.1 hh.2
    simp only [gaussianValue,dite_eq_left hb,profile_square,LargeBudget.polar]
    exact ⟨by simpa only [profile_square] using block_free_positive ha hp hm hb,
      h.1,⟨fun hlt he => hlt.ne (h.2.mpr he),
        fun hne => lt_of_le_of_ne h.1 (fun he => hne (h.2.mp he))⟩⟩

/-- Pass from fixed-level approximations to the actual width sequence.
Both the width and the dyadic level range independently over all naturals. -/
theorem width_limit {V : ℕ → EReal} {v δ : ℕ → ℝ} {c : ℝ}
    (hfin : ∀ᶠ n in atTop, V n ≠ ⊥ ∧ V n ≠ ⊤)
    (hv : Tendsto v atTop (𝓝 c)) (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ l, ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, |(V n).toReal - v l| ≤ δ l+ε) :
    FiniteLimit V c := by
  refine ⟨hfin,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have he : (0:ℝ)<ε/4 := by positivity
  obtain ⟨l,hl,hd⟩ := ((Metric.tendsto_nhds.mp hv (ε/4) he).and (hδ.eventually_lt_const he)).exists
  filter_upwards [hclose l (ε/4) he] with n hn
  rw [Real.dist_eq] at hl ⊢
  linarith [abs_sub_le (V n).toReal (v l) c]

theorem dyadic_error_zero {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (C : ℝ) :
    Tendsto (fun l => C*sqrt (∫ x, (average a l x-a x)^2 ∂unitLaw)) atTop (𝓝 0) := by
  simpa only [sqrt_zero,mul_zero,Function.comp_apply] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp (averages_l2 h2).1).const_mul C

end
end MuonOutlier.DyadicSpectrum
