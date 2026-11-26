import MuonOutlier.DyadicEntropy
import MuonOutlier.DyadicEnergy
import MuonOutlier.ContinuumGaussianLimit
/-! Identification of discrete spectral rates and Gaussian free values
with the integrals of actual dyadic conditional means. -/
namespace MuonOutlier.DyadicSpectrum
open MeasureTheory Filter Set Real BlockDual ContinuumGaussian
open scoped ENNReal Topology BigOperators
noncomputable section

def weight (n : ℕ) (_ : Fin (2^n)) : ℝ := 1/(2:ℝ)^n
def mass (a : ℝ → ℝ) (n : ℕ) (j : Fin (2^n)) := ∫ x in cell n j, a x ∂unitLaw

theorem weight_pos {n} (j : Fin (2^n)) : 0<weight n j := by unfold weight;positivity

theorem mass_eq (a : ℝ → ℝ) (n : ℕ) (j : Fin (2^n)) :
    mass a n j = weight n j * meanOn a n j := by
  unfold mass weight meanOn;field_simp

theorem mass_pos {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    {n} (j : Fin (2^n)) : 0<mass a n j := by rw [mass_eq];exact mul_pos (weight_pos _) (meanOn_pos ha hp n j)

theorem weight_sum (n : ℕ) : ∑ j, weight n j = 1 := by
  simp [weight,Finset.sum_const,nsmul_eq_mul,one_div]

theorem integral_average_apply {a : ℝ → ℝ} (ha : Integrable a unitLaw) (F : ℝ → ℝ) (n : ℕ) :
    (∫ x, F (average a n x) ∂unitLaw) = ∑ j, weight n j * F (meanOn a n j) := by
  let f := fun x => F (average a n x)
  have he (j : Fin (2^n)) : f =ᵐ[unitLaw.restrict (cell n j)] fun _ => F (meanOn a n j) := by
    filter_upwards [ae_restrict_mem (μ:=unitLaw) (filtration.le n _ (cell_level n j))] with x hx
    exact congrArg F (average_on_cell ha hx)
  have hi (j : Fin (2^n)) : IntegrableOn f (cell n j) unitLaw :=
    (integrable_const _).congr (he j).symm
  have h := integral_iUnion_fintype (fun j => filtration.le n _ (cell_level n j)) (cells_disjoint n) hi
  rw [cells_union] at h
  have hfull : unitLaw.restrict (Ico 0 1) = unitLaw := by rw [unitLaw,Measure.restrict_restrict measurableSet_Ico,inter_self]
  rw [hfull] at h
  change (∫ x, f x ∂unitLaw) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_congr_ae (he j),setIntegral_const,cell_mass];rfl

theorem angular_entropy {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    (hm : ∫ x, a x ∂unitLaw = 1) (n : ℕ) :
    ENNReal.ofReal (angularRate (weight n) (mass a n)) = entropy (average a n) := by
  have htotal := (integral_cells ha n).symm.trans hm
  change ∑ j, mass a n j = 1 at htotal
  have hR j : 0 ≤ radialRate (meanOn a n j) := by
    unfold radialRate;linarith [Real.log_le_sub_one_of_pos (meanOn_pos ha hp n j)]
  have he : (∑ j, weight n j * radialRate (meanOn a n j)) = angularRate (weight n) (mass a n) := by
    have hg j : weight n j * radialRate (meanOn a n j) =
        (mass a n j-weight n j+weight n j*log (weight n j/mass a n j))/2 := by
      rw [mass_eq,show weight n j / (weight n j * meanOn a n j) = (meanOn a n j)⁻¹ by
        field_simp [(weight_pos j).ne',(meanOn_pos ha hp n j).ne'],Real.log_inv]
      unfold radialRate;ring
    simp_rw [hg]
    rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,htotal,weight_sum]
    simp [angularRate]
  rw [← he,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (weight_pos j).le (hR j)),entropy_of_average ha]
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.ofReal_mul (weight_pos j).le,cell_measure,mul_comm];rfl

theorem root_profile (a : ℝ → ℝ) (n : ℕ) (α : ℝ) (j : Fin (2^n)) :
    kktRoot (weight n) (mass a n) α j = weight n j * profile α (meanOn a n j) := by
  unfold kktRoot profile
  rw [mass_eq,show (weight n j)^2+4*α*(weight n j*meanOn a n j)^2 =
    (weight n j)^2*(1+4*α*(meanOn a n j)^2) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (weight_pos j).le]
  ring

theorem root_budget {a : ℝ → ℝ} (ha : Integrable a unitLaw) (n : ℕ) (α : ℝ) :
    gaussianRate (weight n) (kktRoot (weight n) (mass a n) α) =
      ∫ x, radialRate (profile α (average a n x)) ∂unitLaw := by
  rw [integral_average_apply ha (fun z => radialRate (profile α z))]
  unfold gaussianRate
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [root_profile,mul_div_cancel_left₀ _ (weight_pos j).ne']
  unfold radialRate;ring

theorem root_value {a : ℝ → ℝ} (ha : Integrable a unitLaw) (n : ℕ) (α : ℝ) (hα : 0≤α) :
    dualSq (mass a n) (kktRoot (weight n) (mass a n) α) =
      ∫ x, (average a n x)^2/profile α (average a n x) ∂unitLaw := by
  rw [integral_average_apply ha (fun z => z^2 / profile α z)]
  unfold dualSq
  apply Finset.sum_congr rfl
  intro j _
  rw [root_profile,mass_eq]
  have hpf : 0 < profile α (meanOn a n j) := by unfold profile;positivity
  field_simp [(weight_pos j).ne',hpf.ne']

theorem average_mean {a : ℝ → ℝ} (hm : ∫ x, a x ∂unitLaw = 1) (n : ℕ) :
    ∫ x, average a n x ∂unitLaw = 1 :=
  (integral_condExp (filtration.le n)).trans hm

theorem average_l1_abs {a : ℝ → ℝ} (ha : Integrable a unitLaw) :
    Tendsto (fun n => ∫ x, |average a n x-a x| ∂unitLaw) atTop (𝓝 0) := by
  have hi n : Integrable (average a n-a) unitLaw := integrable_condExp.sub ha
  have h := (ENNReal.tendsto_toReal_zero_iff (fun n => (memLp_one_iff_integrable.mpr (hi n)).eLpNorm_lt_top.ne)).mpr (averages_l1 ha)
  apply h.congr
  intro n
  rw [eLpNorm_one_eq_lintegral_enorm (hi n).1,←integral_norm_eq_lintegral_enorm (hi n).1]
  rfl

theorem block_free_positive {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0<b) :
    let q := multiplier unitLaw ha hp hm hb
    Tendsto (fun n => LargeBudget.free (@weight_pos n) (@mass_pos a ha hp n) b) atTop
      (𝓝 (sqrt (∫ x, (a x)^2/profile (q^2) (a x) ∂unitLaw))) := by
  let qn n := multiplier unitLaw (a:=average a n) integrable_condExp (average_pos ha hp n) (average_mean hm n) hb
  have hv := (positive_budget_approximation unitLaw ha hp hm hb (average a) (fun _ => integrable_condExp)
    (average_pos ha hp) (average_mean hm) (average_l1_abs ha)).2
  apply hv.congr
  intro n
  have hq := multiplier_spec unitLaw (a:=average a n) integrable_condExp (average_pos ha hp n) (average_mean hm n) hb
  have hparam := LargeBudget.parameter_spec (@weight_pos n) (@mass_pos a ha hp n) hb
  have he : gaussianRate (weight n) (kktRoot (weight n) (mass a n) (qn n^2)) = b := by
    rw [root_budget ha]
    simpa only [profile_square,budget,qn] using hq.2
  have hh := (kkt_parameter_existsUnique (@weight_pos n) (@mass_pos a ha hp n) hb).unique
    ⟨sq_pos_of_pos hq.1,he⟩ hparam
  unfold LargeBudget.free
  rw [←hh,root_value ha _ _ (sq_nonneg _)]

theorem block_free_zero {a : ℝ → ℝ} (ha : MemLp a 2 unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x) :
    Tendsto (fun n => LargeBudget.free (@weight_pos n) (@mass_pos a (ha.integrable (by norm_num)) hp n) 0)
      atTop (𝓝 (sqrt (∫ x, a x^2 ∂unitLaw))) := by
  apply (Real.continuous_sqrt.continuousAt.tendsto.comp (averages_l2 ha).2).congr
  intro n
  unfold LargeBudget.free
  simp only [LargeBudget.parameter,lt_irrefl,dite_false]
  rw [root_value (ha.integrable (by norm_num)) _ _ le_rfl]
  simp [profile]
end
end MuonOutlier.DyadicSpectrum
