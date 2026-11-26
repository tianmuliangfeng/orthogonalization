import MuonOutlier.ContinuumZero
import MuonOutlier.ContinuumZeroBlocks

namespace MuonOutlier.ContinuumZero
open MeasureTheory Filter Set Real DyadicSpectrum BlockDual SpectralMatrixLimit
open scoped Topology BigOperators ENNReal
noncomputable section

theorem angular_entropy_pos_cells {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hm : ∫ x, a x ∂unitLaw = 1)
    (n : ℕ) (hcell : ∀ j, 0 < meanOn a n j) :
    ENNReal.ofReal (angularRate (weight n) (mass a n)) = entropy (average a n) := by
  have htotal := (integral_cells ha n).symm.trans hm
  change ∑ j, mass a n j = 1 at htotal
  have hR j : 0 ≤ radialRate (meanOn a n j) := by
    unfold radialRate;linarith [Real.log_le_sub_one_of_pos (hcell j)]
  have he : (∑ j, weight n j * radialRate (meanOn a n j)) = angularRate (weight n) (mass a n) := by
    have hg j : weight n j * radialRate (meanOn a n j) =
        (mass a n j-weight n j+weight n j*log (weight n j/mass a n j))/2 := by
      rw [mass_eq,show weight n j / (weight n j * meanOn a n j) = (meanOn a n j)⁻¹ by
        field_simp [(weight_pos j).ne',(hcell j).ne'],Real.log_inv]
      unfold radialRate;ring
    simp_rw [hg]
    rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,htotal,weight_sum]
    simp [angularRate]
  rw [← he,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (weight_pos j).le (hR j)),entropy_of_average ha]
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.ofReal_mul (weight_pos j).le,cell_measure,mul_comm];rfl

/-- A finite budget that covers all dyadic block masses also covers the
extended entropy of the limit. Fatou's lemma detects positive-measure
zeros even when every dyadic block mean is strictly positive. -/
theorem entropy_le_of_all_blocks {a : ℝ→ℝ} (ha : Integrable a unitLaw)
    (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x) (hm : ∫ x, a x ∂unitLaw = 1) (b : ℝ)
    (hk : ∀ n, mass a n ∈ angularSet (weight n) b) :
    extendedEntropy a ≤ ENNReal.ofReal b := by
  let f := fun n x => ENNReal.ofReal (radialRate (average a n x))
  have hmF n : Measurable (f n) := by
    have h : Measurable (average a n) := stronglyMeasurable_condExp.measurable.mono (filtration.le n) le_rfl
    dsimp [f,radialRate];fun_prop
  have hcell n (j : Fin (2^n)) : 0 < meanOn a n j := mul_pos (by positivity) ((hk n).1 j)
  have hp n : ∀ᵐ x ∂unitLaw, 0 < average a n x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((cells_union n).symm ▸ hx)
    rw [average_on_cell ha hj]
    exact hcell n j
  have hlim : (fun x => liminf (fun n => f n x) atTop) =ᵐ[unitLaw] fun x => extendedRate (a x) := by
    filter_upwards [averages_ae ha,ae_all_iff.mpr hp,hn] with x hx hpos hx0
    apply Tendsto.liminf_eq
    rcases hx0.eq_or_lt with hzero | hpositive
    · rw [← hzero] at hx ⊢
      simp only [extendedRate,le_refl,ite_true]
      apply ENNReal.tendsto_ofReal_atTop.comp
      apply tendsto_atTop.mpr
      intro K
      have hl := Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hx,Eventually.of_forall hpos⟩)
      filter_upwards [hl.eventually_le_atBot (-2*K-1)] with n hlog
      change K ≤ (average a n x-1-log (average a n x))/2
      change log (average a n x) ≤ -2*K-1 at hlog
      linarith [hpos n]
    · simp only [extendedRate,not_le.mpr hpositive,ite_false]
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      unfold radialRate
      exact ((hx.sub_const 1).sub ((Real.continuousAt_log hpositive.ne').tendsto.comp hx)).div_const 2
  have hfatou := lintegral_liminf_le (μ:=unitLaw) (u:=atTop) hmF
  rw [lintegral_congr_ae hlim] at hfatou
  apply hfatou.trans
  apply liminf_le_of_frequently_le (hu_le := ⟨0, Eventually.of_forall fun _ => bot_le⟩)
  apply Eventually.frequently
  exact Eventually.of_forall fun n => (angular_entropy_pos_cells ha hm n (hcell n)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hk n).2.2)

/-- The spherical dyadic gain is one exactly at and above the
extended reverse-entropy threshold, for all nonnegative normalized
profiles, including profiles that vanish on a set of positive measure. -/
theorem sphere_threshold {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw) (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0 ≤ b) :
    sphereValue a b = 1 ↔ extendedEntropy a ≤ ENNReal.ofReal b := by
  have ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  constructor
  · exact fun h => entropy_le_of_all_blocks ha hn hm b ((sphere_level_converges h2 hn hm hb).2.mp h)
  · intro h
    have hp := ((entropy_finite_iff ha hm).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).1
    apply (sphere_level_limit h2 hp hm hb).2.mpr
    have he : extendedEntropy a = entropy a :=
      lintegral_congr_ae (hp.mono fun x hx => by simp [extendedRate, not_le.mpr hx])
    rwa [←he]

end
end MuonOutlier.ContinuumZero
