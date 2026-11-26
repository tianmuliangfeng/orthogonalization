import MuonOutlier.ContinuumZeroGaussian

namespace MuonOutlier.ContinuumZero
open MeasureTheory Filter Set Real DyadicSpectrum GridSpectrum BlockDual ContinuumGaussian
open scoped Topology BigOperators ENNReal
noncomputable section

theorem average_nonneg {a : ℝ → ℝ} (ha : Integrable a unitLaw)
    (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x) (n : ℕ) : ∀ᵐ x ∂unitLaw, 0 ≤ average a n x := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((cells_union n).symm ▸ hx)
  rw [average_on_cell ha hj]
  exact mul_nonneg (by positivity) (mass_nonneg hn n j)

def gaussBlock {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x)
    (hm : ∫ x, a x ∂unitLaw = 1) (b : ℝ) (n : ℕ) :=
  gaussian (a := average a n) integrable_condExp (average_nonneg ha hn n) (average_mean hm n) b

/-- Witness in the Gaussian energy sublevel minimizing the dyadic dual,
including a zero mass in any collection of blocks. -/
theorem gaussBlock_dual {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∃ u ∈ gaussianSet (weight n) b, IsMinOn (dualSq (mass a n)) (gaussianSet (weight n) b) u ∧
      gaussBlock ha hn hm b n = sqrt (dualSq (mass a n) u) := by
  rcases hb.eq_or_lt with hzero | hpos
  · subst b
    rw [gaussian_zero_budget weight_pos]
    refine ⟨weight n,mem_singleton _,by simp [isMinOn_iff],?_⟩
    have he := root_value ha n 0 le_rfl
    rw [kktRoot_zero weight_pos] at he
    simp [profile] at he
    simp [gaussBlock,gaussian,size,he]
  let q := multiplier_nonnegative unitLaw (a:=average a n) integrable_condExp (average_nonneg ha hn n) (average_mean hm n) hpos
  have hq := multiplier_nonnegative_spec unitLaw (a:=average a n) integrable_condExp (average_nonneg ha hn n) (average_mean hm n) hpos
  let u := kktRoot (weight n) (mass a n) (q^2)
  have hu (i) : 0 < u i := (weight_pos i).trans_le (kktRoot_properties weight_pos (sq_nonneg q) i).1
  have hbudget : gaussianRate (weight n) u = b := by
    change gaussianRate (weight n) (kktRoot (weight n) (mass a n) (q^2)) = b
    rw [root_budget ha]
    simpa only [profile_square,budget,q] using hq.2
  have huK : u ∈ gaussianSet (weight n) b := ⟨hu,hbudget.le⟩
  have hsp : ∃ i, 0 < mass a n i := by
    by_contra! hz
    have hsum : ∑ i, mass a n i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hz i) (mass_nonneg hn n i)
    have h1 := (integral_cells ha n).symm.trans hm
    change ∑ i, mass a n i = 1 at h1
    linarith
  obtain ⟨i,hi⟩ := hsp
  have hposD (z : Fin (2^n) → ℝ) (hz : ∀ i, 0 < z i) : 0 < dualSq (mass a n) z :=
    (div_pos (sq_pos_of_pos hi) (hz i)).trans_le
      (Finset.single_le_sum (f:=fun j => (mass a n j)^2 / z j)
        (fun j _ => div_nonneg (sq_nonneg _) (hz j).le) (Finset.mem_univ i))
  obtain ⟨hf,heq,_⟩ := optimal_scales_of_support huK hu (mass_nonneg hn n)
    (sqrt_pos.mpr (hposD u hu)) (sq_sqrt (hposD u hu).le) (kkt_support weight_pos (sq_pos_of_pos hq.1) hbudget)
  refine ⟨u,huK,isMinOn_iff.mpr ?_,?_⟩
  · intro z hz
    have hle := weak_duality hz.1 (sqrt_pos.mpr (hposD z hz.1)) (sq_sqrt (hposD z hz.1).le) (hf.2 z hz)
    rw [heq] at hle
    have hsq := (sq_le_sq₀ (sqrt_nonneg _) (sqrt_nonneg _)).mpr hle
    simpa only [sq_sqrt (hposD u hu).le, sq_sqrt (hposD z hz.1).le] using hsq
  · simp only [gaussBlock,gaussian,dite_eq_left hpos,u,root_value ha n _ (sq_nonneg q),q]

theorem gaussBlock_levels {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0 ≤ b) :
    let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    Monotone (gaussBlock ha hn hm b) ∧
      Tendsto (gaussBlock ha hn hm b) atTop (𝓝 (gaussian ha hn hm b)) := by
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    obtain ⟨u,hu,hm1,he1⟩ := gaussBlock_dual ha hn hm hb n
    obtain ⟨v,hv,_,he2⟩ := gaussBlock_dual ha hn hm hb (n+1)
    have hh : merge v ∈ gaussianSet (weight n) b := ⟨merge_pos hv.1, (merge_gaussian_rate hv.1).trans hv.2⟩
    rw [he1,he2]
    apply sqrt_le_sqrt
    apply (isMinOn_iff.mp hm1 (merge v) hh).trans
    rw [←merge_mass ha n]
    exact merge_dual hv.1 _
  · have hL2 := dyadic_error_zero h2 1
    simp only [one_mul] at hL2
    exact gaussian_approx h2 hn hm (average a) (fun _ => h2.condExp (by norm_num))
      (average_nonneg ha hn) (average_mean hm) (average_l1_abs ha) hL2 b

end
end MuonOutlier.ContinuumZero
