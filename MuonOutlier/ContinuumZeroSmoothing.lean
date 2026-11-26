import MuonOutlier.ContinuumZero
import MuonOutlier.ContinuumZeroBlocks

namespace MuonOutlier.ContinuumZero
open MeasureTheory ProbabilityTheory Filter Set Real
open GridSpectrum DyadicSpectrum SpectralSequence SpectralMatrixLimit MatrixBlockObjective
open ContinuumGaussian BlockDual
open scoped Topology BigOperators ENNReal
noncomputable section

def fraction (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem fraction_bounds (k : ℕ) : 0 < fraction k ∧ fraction k ≤ 1 := by
  unfold fraction
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : (0:ℝ)<k+1)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem fraction_limit : Tendsto fraction atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem mix_pos {a : ℝ → ℝ} (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x) (k : ℕ) :
    ∀ᵐ x ∂unitLaw, 0 < mix (fraction k) (a x) :=
  hn.mono fun _ hx => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (fraction_bounds k).2) hx)
    (fraction_bounds k).1

theorem mix_mass {a : ℝ → ℝ} (ha : Integrable a unitLaw) (n : ℕ) (t : ℝ) (j : Fin (2^n)) :
    mass (mix t ∘ a) n j = (1-t)*mass a n j+t*weight n j := by
  change (∫ x in DyadicSpectrum.cell n j, (1-t)*a x+t ∂unitLaw) = _
  rw [integral_add (ha.integrableOn.const_mul _) (integrable_const _),integral_const_mul,setIntegral_const,
    DyadicSpectrum.cell_mass]
  simp [mass,weight,smul_eq_mul,mul_comm]

theorem mix_sphere_bounds {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0≤b) (k : ℕ) :
    let t := fraction k
    (1-t)*sphereValue a b ≤ sphereValue (mix t ∘ a) b ∧
      sphereValue (mix t ∘ a) b ≤ (1-t)*sphereValue a b+t := by
  let t := fraction k
  have ht := fraction_bounds k
  have ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hm' := mix_normalized ha hm t
  have hp := mix_pos hn k
  have hlo := (sphere_level_converges h2 hn hm hb).1
  have hhi := (sphere_level_limit (mix_mem h2 t) hp hm' hb).1
  let V := fun n => angValue (weight n) (mass a n) b
  let W := fun n => angValue (weight n) (mass (mix t ∘ a) n) b
  have bounds (n : ℕ) : (1-t)*V n ≤ W n ∧ W n ≤ (1-t)*V n+t := by
    have hs := (integral_cells ha n).symm.trans hm
    have hs' := (integral_cells ((mix_mem h2 t).integrable (by norm_num)) n).symm.trans hm'
    obtain ⟨u,hu,_,huF,hug,huM,_,_⟩ := angular_optimum_nonnegative (mass_nonneg hn n) hs weight_pos (weight_sum n) hb
    obtain ⟨v,hv,_,hvF,hvg,hvM,_,_⟩ := angular_optimum
      (s:=mass (mix t ∘ a) n) (fun j => mass_pos ((mix_mem h2 t).integrable (by norm_num)) hp j)
      hs' weight_pos (weight_sum n) hb
    have hθ : weight n ∈ angularSet (weight n) b :=
      ⟨weight_pos,weight_sum _,((angularRate_zero_iff weight_pos weight_pos (weight_sum n) (weight_sum n)).2.mpr rfl).trans_le hb⟩
    have hflo (y : Fin (2^n) → ℝ) (hy : Feasible (angularSet (weight n) b) y) : 0 ≤ gain (weight n) y :=
      Finset.sum_nonneg fun j _ => mul_nonneg (weight_pos _).le (hy.1 j)
    have hfhi (y : Fin (2^n) → ℝ) (hy : Feasible (angularSet (weight n) b) y) : gain (weight n) y ≤ 1 :=
      weak_duality weight_pos zero_lt_one (by rw [(simplex_dual_floor weight_pos (weight_sum n) (weight_sum n)).2.mpr rfl]; norm_num)
        (hy.2 _ hθ)
    have hlinear (y : Fin (2^n) → ℝ) : gain (mass (mix t ∘ a) n) y =
        (1-t)*gain (mass a n) y+t*gain (weight n) y := by
      simp only [gain,mix_mass ha,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    change (1-t)*sSup _ ≤ sSup _ ∧ sSup _ ≤ (1-t)*sSup _+t
    rw [huM.csSup_eq,hvM.csSup_eq]
    constructor
    · have hc := hvM.2 ⟨_,huF,rfl⟩
      rw [hlinear,hug] at hc
      linarith [mul_nonneg ht.1.le (hflo _ huF)]
    · have hc := mul_le_mul_of_nonneg_left (huM.2 ⟨_,hvF,rfl⟩) (sub_nonneg.mpr ht.2)
      rw [←hvg,hlinear]
      linarith [mul_le_mul_of_nonneg_left (hfhi _ hvF) ht.1.le]
  exact ⟨le_of_tendsto_of_tendsto (hlo.const_mul _) hhi (Eventually.of_forall fun n=>(bounds n).1),
    le_of_tendsto_of_tendsto hhi ((hlo.const_mul _).add_const _) (Eventually.of_forall fun n=>(bounds n).2)⟩

theorem mix_sphere_limit {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0≤b) :
    Tendsto (fun k => sphereValue (mix (fraction k) ∘ a) b) atTop (𝓝 (sphereValue a b)) := by
  have h := ((tendsto_const_nhds (x:=1)).sub fraction_limit).mul_const (sphereValue a b)
  simp only [sub_zero,one_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h (by simpa using h.add fraction_limit)
    (fun n=>(mix_sphere_bounds h2 hn hm hb n).1) (fun n=>(mix_sphere_bounds h2 hn hm hb n).2)

end
end MuonOutlier.ContinuumZero
