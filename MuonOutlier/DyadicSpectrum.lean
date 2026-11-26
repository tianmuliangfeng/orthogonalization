import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Actual equal dyadic intervals, their filtration, and its limits on
Lebesgue probability restricted to (0,1]. Individual dyadic endpoints
have zero Lebesgue mass. -/
namespace MuonOutlier.DyadicSpectrum
open Set MeasureTheory Filter Real
open scoped Topology ENNReal BigOperators

noncomputable def unitLaw : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)

noncomputable instance unit_probability : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw,Real.volume_Ico]

noncomputable def code (n : ℕ) (x : ℝ) : ℤ := ⌊(2:ℝ)^n*x⌋

theorem code_measurable (n : ℕ) : Measurable (code n) := by unfold code;fun_prop

theorem code_parent (n : ℕ) (x : ℝ) : code (n+1) x/2 = code n x := by
  unfold code
  have h := Int.floor_div_natCast ((2:ℝ)^(n+1)*x) 2
  norm_num only [Nat.cast_ofNat] at h
  rw [← h,pow_succ]
  congr 1;ring

noncomputable abbrev level (n : ℕ) := MeasurableSpace.comap (code n) (inferInstance : MeasurableSpace ℤ)

theorem levels_mono : Monotone level := by
  apply monotone_nat_of_le_succ
  intro n
  have h : @Measurable ℝ ℤ (level (n+1)) _ (code (n+1)) := measurable_iff_comap_le.mpr le_rfl
  have hc : Measurable (fun k : ℤ => k/2) := measurable_of_countable _
  have he : (fun k : ℤ => k/2) ∘ code (n+1) = code n := funext (code_parent n)
  exact measurable_iff_comap_le.mp (he ▸ hc.comp h)

noncomputable def filtration : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq := level
  mono' := levels_mono
  le' n := (code_measurable n).comap_le

theorem cell_description (n : ℕ) (k : ℤ) : code n ⁻¹' {k} =
    Ico ((k:ℝ)/(2:ℝ)^n) (((k:ℝ)+1)/(2:ℝ)^n) := by
  ext z
  have hp : 0<(2:ℝ)^n := by positivity
  simp only [code,mem_preimage,mem_singleton_iff,Int.floor_eq_iff,mem_Ico,div_le_iff₀ hp,
    lt_div_iff₀ hp,mul_comm z]

theorem rounded_tendsto (x : ℝ) : Tendsto (fun n => (code n x:ℝ)/(2:ℝ)^n) atTop (𝓝 x) := by
  have H : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ H
  intro n
  have hp : 0<(2:ℝ)^n := by positivity
  have h1 : (code n x:ℝ) ≤ 2^n*x := Int.floor_le _
  have h2 : 2^n*x < (code n x:ℝ)+1 := Int.lt_floor_add_one _
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr (by linarith)))]
  rw [neg_sub,sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
  linarith

/-- The rounded coordinate converges pointwise to the identity. Thus
the dyadic cells generate all the Borel sets, on the full real line. -/
theorem filtration_generates : (⨆ n, filtration n) = (inferInstance : MeasurableSpace ℝ) := by
  have hm (n : ℕ) : @Measurable ℝ ℤ (⨆ n, filtration n) _ (code n) := measurable_iff_comap_le.mpr
    (show filtration n ≤ (⨆ n, filtration n) from le_iSup _ n)
  have hstep n : @Measurable ℝ ℝ (⨆ n, filtration n) (borel ℝ) (fun x => (code n x:ℝ)/(2:ℝ)^n) :=
    (show Measurable (fun k : ℤ => (k:ℝ)/(2:ℝ)^n) from measurable_of_countable _).comp (hm n)
  have hid : @Measurable ℝ ℝ (⨆ n, filtration n) (borel ℝ) id := @measurable_of_tendsto_metrizable ℝ ℝ (⨆ n, filtration n) _ _ (borel ℝ) _ _ _ hstep
    (tendsto_pi_nhds.mpr rounded_tendsto)
  have hidlem := @Measurable.comap_le _ _ (⨆ n, filtration n) (borel ℝ) id hid
  exact le_antisymm (iSup_le filtration.le) (by rwa [MeasurableSpace.comap_id] at hidlem)

noncomputable def average (a : ℝ → ℝ) (n : ℕ) := unitLaw[a | filtration n]

/-- Dyadic conditional means converge a.e. for all integrable profiles,
even when the chosen representative is only almost-everywhere measurable. -/
theorem averages_ae {a : ℝ → ℝ} (ha : Integrable a unitLaw) :
    ∀ᵐ x ∂unitLaw, Tendsto (fun n => average a n x) atTop (𝓝 (a x)) := by
  have hh := tendsto_ae_condExp (μ := unitLaw) (ℱ := filtration) a
  rw [filtration_generates] at hh
  have he := condExp_of_aestronglyMeasurable' le_rfl ha.aestronglyMeasurable ha
  filter_upwards [hh,he] with x hx hxe
  exact hxe ▸ hx

theorem averages_l1 {a : ℝ → ℝ} (ha : Integrable a unitLaw) :
    Tendsto (fun n => eLpNorm (average a n-a) 1 unitLaw) atTop (𝓝 0) := by
  have hh := tendsto_eLpNorm_condExp (μ := unitLaw) (ℱ := filtration) a
  rw [filtration_generates] at hh
  have he := condExp_of_aestronglyMeasurable' le_rfl ha.aestronglyMeasurable ha
  apply hh.congr
  intro n
  exact eLpNorm_congr_ae (he.mono (fun x hx => congrArg ((average a n x)- ·) hx))

end MuonOutlier.DyadicSpectrum
