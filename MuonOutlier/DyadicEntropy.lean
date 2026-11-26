import MuonOutlier.DyadicCells
import MuonOutlier.BlockDual
/-! Extended reverse entropy on the actual dyadic spectral partitions. -/
namespace MuonOutlier.DyadicSpectrum
open Set MeasureTheory Filter Real BlockDual
open scoped ENNReal Topology BigOperators
noncomputable section

def entropy (a : ℝ → ℝ) := ∫⁻ x, ENNReal.ofReal (radialRate (a x)) ∂unitLaw

def meanOn (a : ℝ → ℝ) (n : ℕ) (j : Fin (2^n)) :=
  (2:ℝ)^n * ∫ x in cell n j, a x ∂unitLaw

theorem meanOn_pos {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    (n : ℕ) (j : Fin (2^n)) : 0 < meanOn a n j := by
  apply mul_pos (by positivity)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_mono Measure.restrict_le_self (hp.mono fun _ hx => hx.le)) ha.integrableOn).mpr
  have he : Function.support a ∩ cell n j =ᵐ[unitLaw] cell n j := by
    filter_upwards [hp] with x hx
    simp [Function.mem_support,hx.ne']
  rw [measure_congr he,cell_measure]
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem average_pos {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    (n : ℕ) : ∀ᵐ x ∂unitLaw, 0<average a n x := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((cells_union n).symm ▸ hx)
  rw [average_on_cell ha hj]
  exact meanOn_pos ha hp n j

theorem entropy_cells (a : ℝ → ℝ) (n : ℕ) :
    entropy a = ∑ j, ∫⁻ x in cell n j, ENNReal.ofReal (radialRate (a x)) ∂unitLaw := by
  have h := lintegral_iUnion (μ := unitLaw) (fun j => filtration.le n _ (cell_level n j))
    (cells_disjoint n) (fun x => ENNReal.ofReal (radialRate (a x)))
  rw [cells_union,tsum_fintype] at h
  rw [←h]
  unfold entropy
  congr 1
  rw [unitLaw,Measure.restrict_restrict measurableSet_Ico,inter_self]

theorem entropy_of_average {a : ℝ → ℝ} (ha : Integrable a unitLaw) (n : ℕ) :
    entropy (average a n) = ∑ j, ENNReal.ofReal (radialRate (meanOn a n j)) * unitLaw (cell n j) := by
  rw [entropy_cells _ n]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∫⁻ _ in cell n j, ENNReal.ofReal (radialRate (meanOn a n j)) ∂unitLaw := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := unitLaw) (filtration.le n _ (cell_level n j))] with x hx
      rw [average_on_cell ha hx];rfl
    _ = _ := by simp

private theorem tangent {t z : ℝ} (ht : 0<t) (hz : 0<z) :
    radialRate t + (1-1/t)/2 * (z-t) ≤ radialRate z := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz ht)
  rw [Real.log_div hz.ne' ht.ne'] at h
  unfold radialRate
  field_simp [ht.ne'] at h ⊢
  nlinarith

theorem entropy_average_le {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    (n : ℕ) : entropy (average a n) ≤ entropy a := by
  rw [entropy_of_average ha,entropy_cells a n]
  apply Finset.sum_le_sum
  intro j _
  let μ := unitLaw.restrict (cell n j)
  let t := meanOn a n j
  have ht : 0<t := meanOn_pos ha hp n j
  have hμp : ∀ᵐ x ∂μ, 0<a x := ae_mono Measure.restrict_le_self hp
  have hnon : 0 ≤ᵐ[μ] fun x => radialRate (a x) := hμp.mono (fun x hx => by
    change 0 ≤ (a x-1-Real.log (a x))/2
    linarith [Real.log_le_sub_one_of_pos hx])
  by_cases hfin : (∫⁻ x, ENNReal.ofReal (radialRate (a x)) ∂μ) = ∞
  · exact hfin ▸ le_top
  have hmeas : AEStronglyMeasurable (fun x => radialRate (a x)) μ := by
    have h : Measurable radialRate := by unfold radialRate;fun_prop
    exact (h.comp_aemeasurable ha.integrableOn.aemeasurable).aestronglyMeasurable
  have hr := (lintegral_ofReal_ne_top_iff_integrable hmeas hnon).mp hfin
  have he : (∫ x, a x ∂μ) = μ.real univ*t := by
    simp only [μ,Measure.real,Measure.restrict_apply_univ]
    change _ = (unitLaw.real (cell n j))*_
    rw [cell_mass];dsimp [t,meanOn];field_simp
  let d := (1-1/t)/2
  have h₀ : Integrable (fun x => a x-t) μ := ha.integrableOn.sub (integrable_const t)
  have hi := integral_mono_ae ((integrable_const (radialRate t)).add (h₀.const_mul d)) hr
    (hμp.mono (fun x hx => tangent ht hx))
  change (∫ x, radialRate t+d*(a x-t) ∂μ) ≤ _ at hi
  rw [integral_add (integrable_const _) (h₀.const_mul d),integral_const_mul,
    integral_sub ha.integrableOn (integrable_const t), he, integral_const, integral_const,
    smul_eq_mul,smul_eq_mul,sub_self,mul_zero,add_zero] at hi
  change ENNReal.ofReal (radialRate t)*unitLaw (cell n j) ≤ ∫⁻ x, ENNReal.ofReal (radialRate (a x)) ∂μ
  rw [← ofReal_integral_eq_lintegral_ofReal hr hnon]
  convert ENNReal.ofReal_le_ofReal hi using 1
  rw [ENNReal.ofReal_mul (by positivity),Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp [μ,mul_comm]

theorem entropy_refinement {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x) :
    Monotone (fun n => entropy (average a n)) := by
  intro n m hnm
  have H := entropy_average_le (a:=average a m) integrable_condExp (average_pos ha hp m) n
  have he := condExp_condExp_of_le (f:=a) (μ:=unitLaw) (filtration.mono hnm) (filtration.le m)
  have hE : entropy (average (average a m) n) = entropy (average a n) :=
    lintegral_congr_ae (he.mono (fun _ hx => congrArg (fun t => ENNReal.ofReal (radialRate t)) hx))
  simpa only [hE] using H

/-- Reverse-entropy thresholds increase to the extended integral, including infinity. -/
theorem entropy_limit {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x) :
    (⨆ n, entropy (average a n)) = entropy a ∧
    Tendsto (fun n => entropy (average a n)) atTop (𝓝 (entropy a)) := by
  let f := fun n x => ENNReal.ofReal (radialRate (average a n x))
  have hm n : Measurable (f n) := by
    have h : Measurable (average a n) := stronglyMeasurable_condExp.measurable.mono (filtration.le n) le_rfl
    dsimp [f,radialRate];fun_prop
  have he : (fun x => liminf (fun n => f n x) atTop) =ᵐ[unitLaw] fun x => ENNReal.ofReal (radialRate (a x)) := by
    filter_upwards [averages_ae ha,hp] with x hx hpos
    apply Tendsto.liminf_eq
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    unfold radialRate
    exact ((hx.sub_const 1).sub ((Real.continuousAt_log hpos.ne').tendsto.comp hx)).div_const 2
  have hL := tendsto_atTop_iSup (entropy_refinement ha hp)
  have hlow := lintegral_liminf_le (μ:=unitLaw) (u:=atTop) hm
  rw [lintegral_congr_ae he] at hlow
  have eq := le_antisymm (iSup_le (entropy_average_le ha hp)) (hlow.trans_eq hL.liminf_eq)
  exact ⟨eq,eq ▸ hL⟩

/-- Under the stated probability normalization the extended entropy is
minus one half the mean log. Nonintegrable log has infinite negative part,
since its positive part is bounded by the integrable profile. -/
theorem entropy_log {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    (hm : ∫ x, a x ∂unitLaw = 1) :
    (Integrable (fun x => log (a x)) unitLaw →
      entropy a = ENNReal.ofReal (-(∫ x, log (a x) ∂unitLaw)/2)) ∧
    (entropy a = ∞ ↔ ¬ Integrable (fun x => log (a x)) unitLaw) ∧
    Integrable (fun x => max (log (a x)) 0) unitLaw := by
  have hn : 0 ≤ᵐ[unitLaw] fun x => radialRate (a x) := hp.mono fun x hx => by
    change 0 ≤ (a x-1-log (a x))/2
    linarith [Real.log_le_sub_one_of_pos hx]
  have hmeas : Measurable radialRate := by unfold radialRate;fun_prop
  have he := lintegral_ofReal_ne_top_iff_integrable
    (hmeas.comp_aemeasurable ha.aemeasurable).aestronglyMeasurable hn
  have hi : Integrable (fun x => radialRate (a x)) unitLaw ↔ Integrable (fun x => log (a x)) unitLaw := by
    constructor
    · intro h
      exact (((ha.sub (integrable_const 1)).sub (h.const_mul 2))).congr (ae_of_all _ (fun x => by
        change a x-1-2*((a x-1-log (a x))/2)=log (a x);ring))
    · intro h
      exact (((ha.sub (integrable_const 1)).sub h).div_const 2)
  refine ⟨?_,?_,?_⟩
  · intro hl
    rw [entropy,←ofReal_integral_eq_lintegral_ofReal (hi.mpr hl) hn]
    congr 1
    have hdiff : Integrable (fun x => a x-1) unitLaw := ha.sub (integrable_const 1)
    simp only [radialRate,integral_div]
    rw [integral_sub hdiff hl,integral_sub ha (integrable_const 1),hm]
    simp
  · have h : entropy a ≠ ∞ ↔ Integrable (fun x => log (a x)) unitLaw := he.trans hi
    simpa only [not_not] using h.not
  · apply ha.mono' ((ha.aemeasurable.log.max aemeasurable_const).aestronglyMeasurable)
    filter_upwards [hp] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Real.log_le_sub_one_of_pos hx]) hx.le

end
end MuonOutlier.DyadicSpectrum
