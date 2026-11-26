import MuonOutlier.DyadicSpectrum

/-! Exact spectral masses on the equal dyadic intervals. The left- and
right-closed interval conventions induce identical probability laws. -/
namespace MuonOutlier.DyadicSpectrum
open Set MeasureTheory Filter Real
open scoped Topology ENNReal BigOperators

theorem unitLaw_Ioc : unitLaw = volume.restrict (Ioc (0:ℝ) 1) :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc

def cell (n : ℕ) (j : Fin (2^n)) := code n ⁻¹' {(j.val : ℤ)}

theorem cell_interval (n : ℕ) (j : Fin (2^n)) : cell n j =
    Ico ((j:ℝ)/2^n) (((j:ℝ)+1)/2^n) := by
  simpa [cell] using cell_description n j.val

theorem cell_subset (n : ℕ) (j : Fin (2^n)) : cell n j ⊆ Ico 0 1 := by
  rw [cell_interval]
  have hj : (j:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast j.isLt
  have h2 : (0:ℝ)<2^n := by positivity
  exact fun x h => ⟨(by positivity : 0 ≤ (j:ℝ)/2^n).trans h.1,
    h.2.trans_le ((div_le_one h2).mpr hj)⟩

theorem cell_level (n : ℕ) (j : Fin (2^n)) : MeasurableSet[filtration n] (cell n j) :=
  ⟨_,measurableSet_singleton _,rfl⟩

theorem cells_union (n : ℕ) : ⋃ j, cell n j = Ico 0 1 := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact cell_subset n j hj
  · intro h
    have h2 : (0:ℝ)<2^n := by positivity
    have h1 : 0 ≤ code n x := Int.floor_nonneg.mpr (mul_nonneg h2.le h.1)
    have hl : code n x < (2:ℤ)^n := by
      apply Int.floor_lt.mpr
      push_cast
      nlinarith [mul_lt_mul_of_pos_left h.2 h2]
    have hj : (code n x).toNat < (2:ℕ)^n := by
      exact_mod_cast (show ((code n x).toNat:ℤ) < ((2:ℕ)^n:ℕ) by
        rw [Int.toNat_of_nonneg h1]; exact_mod_cast hl)
    exact mem_iUnion.mpr ⟨⟨_,hj⟩,show code n x = ((code n x).toNat:ℤ) from (Int.toNat_of_nonneg h1).symm⟩

theorem cells_disjoint (n : ℕ) : Pairwise (fun i j => Disjoint (cell n i) (cell n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  change code n x = (i.val:ℤ) at hx
  change code n x = (j.val:ℤ) at hy
  exact hij (Fin.ext (by exact_mod_cast hx.symm.trans hy))

theorem cell_measure (n : ℕ) (j : Fin (2^n)) :
    unitLaw (cell n j) = ENNReal.ofReal (1/(2:ℝ)^n) := by
  rw [unitLaw,Measure.restrict_apply (filtration.le n _ (cell_level n j)),
    inter_eq_self_of_subset_left (cell_subset n j),cell_interval,Real.volume_Ico]
  congr 1;ring

theorem cell_mass (n : ℕ) (j : Fin (2^n)) : unitLaw.real (cell n j) = 1/(2:ℝ)^n := by
  rw [Measure.real,cell_measure,ENNReal.toReal_ofReal (by positivity)]

theorem average_constant {a : ℝ → ℝ} {n : ℕ} {x y : ℝ} (h : code n x = code n y) :
    average a n x = average a n y := by
  have hm : Measurable[filtration n] (average a n) := stronglyMeasurable_condExp.measurable
  obtain ⟨u,_,hu⟩ := hm (measurableSet_singleton (average a n y))
  have hy : y ∈ (average a n) ⁻¹' {average a n y} := rfl
  rw [←hu] at hy
  have hx : x ∈ code n ⁻¹' u := by change code n x ∈ u; rw [h];exact hy
  rw [hu] at hx
  exact hx

theorem average_on_cell {a : ℝ → ℝ} (ha : Integrable a unitLaw) {n : ℕ}
    {j : Fin (2^n)} {x : ℝ} (hx : x ∈ cell n j) :
    average a n x = (2:ℝ)^n * ∫ y in cell n j, a y ∂unitLaw := by
  have h := setIntegral_condExp (filtration.le n) ha (cell_level n j)
  have hh : (∫ y in cell n j, (unitLaw[a | filtration n]) y ∂unitLaw) =
      (1/(2:ℝ)^n) * average a n x := by
    rw [←cell_mass n j,←smul_eq_mul,←setIntegral_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := unitLaw) (filtration.le n _ (cell_level n j))] with y hy
    exact average_constant ((show code n y = (j.val:ℤ) from hy).trans (show code n x = (j.val:ℤ) from hx).symm)
  rw [←h,hh]
  field_simp

theorem integral_cells {a : ℝ → ℝ} (ha : Integrable a unitLaw) (n : ℕ) :
    (∫ x, a x ∂unitLaw) = ∑ j, ∫ x in cell n j, a x ∂unitLaw := by
  rw [←integral_iUnion_fintype (fun j => filtration.le n _ (cell_level n j)) (cells_disjoint n)
    (fun _ => ha.integrableOn),cells_union]
  congr 1
  rw [unitLaw,Measure.restrict_restrict measurableSet_Ico,inter_self]

end MuonOutlier.DyadicSpectrum
