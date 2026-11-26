import MuonOutlier.SampleHullGeometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Independent sample bounds via leave-one-out counting and halfspace depth. -/
namespace MuonOutlier.SampleHull
open Set MeasureTheory Metric
open scoped BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

abbrev draws (μ : Measure E) (n : ℕ) : Measure (Fin n → E) := Measure.pi fun _ => μ

def miss (n : ℕ) : Set (Fin n → E) := {X | 0 < distance X}

def improves {n : ℕ} (i : Fin (n+1)) : Set (Fin (n+1) → E) :=
  {X | distance X < distance (i.removeNth X)}

theorem measurable_miss (n : ℕ) : MeasurableSet (miss (E:=E) n) :=
  measurableSet_lt measurable_const continuous_distance.measurable

theorem measurable_improves {n : ℕ} (i : Fin (n+1)) : MeasurableSet (improves (E:=E) i) := by
  apply measurableSet_lt continuous_distance.measurable
  exact continuous_distance.measurable.comp (measurable_pi_iff.mpr (fun j => measurable_pi_apply _))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem insert_improves {n : ℕ} (i : Fin (n+1)) (X : Fin n → E) (z : E)
    (h : infDist (0:E) (convexHull ℝ (insert z (range X))) < distance X) :
    i.insertNth (α:=fun _ => E) z X ∈ improves i := by
  unfold improves
  simp only [mem_ofPred_eq,Fin.removeNth_insertNth]
  unfold distance
  rw [Fin.range_insertNth]
  exact h

/-- The same lower bound holds for every choice of distinguished sample. -/
theorem depth_times_miss (μ : Measure E) [IsProbabilityMeasure μ] {α : ℝ}
    (hdepth : ∀ y : E, y ≠ 0 → α ≤ μ.real {z | inner ℝ y z ≤ 0})
    {n : ℕ} [NeZero n] (i : Fin (n+1)) :
    α*(draws μ n).real (miss n) ≤ (draws μ (n+1)).real (improves i) := by
  classical
  let A := improves (E:=E) i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) i
  let g : E × (Fin n → E) → ℝ := (e.symm ⁻¹' A).indicator 1
  have hA := measurable_improves (E:=E) i
  have hg : Integrable g (μ.prod (draws μ n)) :=
    (integrable_const (1:ℝ)).indicator (e.symm.measurable hA)
  have het := (measurePreserving_piFinSuccAbove (fun _ => μ) i).integral_comp e.measurableEmbedding g
  have heq : (draws μ (n+1)).real A = ∫ p, g p ∂μ.prod (draws μ n) := by
    rw [← het,← integral_indicator_one hA]
    apply integral_congr_ae
    filter_upwards with X
    change (improves i).indicator 1 X = (e.symm ⁻¹' A).indicator 1 (e X)
    simp only [Set.indicator,mem_preimage,e.symm_apply_apply]
    rfl
  rw [heq,integral_prod_symm _ hg,mul_comm,← smul_eq_mul,← integral_indicator_const α (measurable_miss n)]
  apply integral_mono ((integrable_const α).indicator (measurable_miss n)) hg.integral_prod_right
  intro X
  by_cases hX : X ∈ miss n
  · rw [Set.indicator_of_mem hX]
    obtain ⟨y,hy,hh⟩ := improves_of_halfspace X hX
    let T : Set E := {z | (z,X) ∈ e.symm ⁻¹' A}
    have hmT : MeasurableSet T := ((e.symm.measurable hA).preimage (measurable_id.prodMk measurable_const))
    have hsub : {z | inner ℝ y z ≤ 0} ⊆ T := by
      intro z hz
      exact insert_improves i X z (hh z hz)
    have hme := (hdepth y hy).trans (measureReal_mono hsub)
    apply hme.trans_eq
    rw [← integral_indicator_one hmT]
    apply integral_congr_ae
    filter_upwards with z
    change T.indicator 1 z = (e.symm ⁻¹' A).indicator 1 (z,X)
    simp only [Set.indicator,T,mem_ofPred_eq,Pi.one_apply]
  · rw [Set.indicator_of_notMem hX]
    apply integral_nonneg
    intro z
    apply Set.indicator_nonneg
    simp

/-- The summed deletion probabilities are bounded by a deterministic
Carathéodory certificate on each sample. -/
theorem miss_bound (μ : Measure E) [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {α : ℝ}
    (hdepth : ∀ y : E, y ≠ 0 → α ≤ μ.real {z | inner ℝ y z ≤ 0})
    {n : ℕ} [NeZero n] :
    ((n+1:ℕ):ℝ)*α*(draws μ n).real (miss n) ≤ (Module.finrank ℝ E:ℝ)+1 := by
  classical
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin (n+1)) _ => depth_times_miss μ hdepth i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [mul_assoc]
  apply he.trans
  have hi i : Integrable ((improves (E:=E) i).indicator (1 : (Fin (n+1) → E) → ℝ)) (draws μ (n+1)) :=
    (integrable_const (1:ℝ)).indicator (measurable_improves i)
  simp_rw [← integral_indicator_one (measurable_improves _)]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply (integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    (integrable_const ((Module.finrank ℝ E:ℝ)+1)) ?_).trans_eq (by simp)
  intro X
  obtain ⟨I,hI,hcert⟩ := exists_certificate X
  simp only [Set.indicator,Pi.one_apply,Finset.sum_boole]
  have hsub : (Finset.univ.filter (fun i => X ∈ improves i)) ⊆ I := by
    intro i hi'
    by_contra h
    have hind := hcert i h
    have hlt := (Finset.mem_filter.mp hi').2
    change distance X < infDist 0 (convexHull ℝ (range (X ∘ i.succAbove))) at hlt
    rw [Set.range_comp,Fin.range_succAbove] at hlt
    exact (not_lt_of_ge hind) hlt
  exact_mod_cast (Finset.card_le_card hsub).trans hI

end
end MuonOutlier.SampleHull
