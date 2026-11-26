import MuonOutlier.SampleHullProbability

namespace MuonOutlier.SampleHull
open Set MeasureTheory Metric
open scoped BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def hit (n : ℕ) : Set (Fin n → E) := {X | (0:E) ∈ convexHull ℝ (range X)}

def depth (μ : Measure E) : ℝ := sInf (range fun y : E => μ.real {z | inner ℝ y z ≤ 0})

omit [BorelSpace E] [SecondCountableTopology E] in
theorem depth_le (μ : Measure E) (y : E) : depth μ ≤ μ.real {z | inner ℝ y z ≤ 0} :=
  csInf_le ⟨0, by rintro _ ⟨z,rfl⟩; exact measureReal_nonneg⟩ (mem_range_self y)

omit [SecondCountableTopology E] in
theorem hit_le_one_sample (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (y : E) :
    (draws μ n).real (hit n) ≤ n*μ.real {z | inner ℝ y z ≤ 0} := by
  let S := {z | inner ℝ y z ≤ 0}
  have hsub : hit n ⊆ ⋃ i : Fin n, (Function.eval i) ⁻¹' S := by
    intro X hX
    by_contra hm
    have hpos : ∀ i, 0 < inner ℝ y (X i) := by
      intro i
      by_contra! hn
      exact hm (mem_iUnion.mpr ⟨i,hn⟩)
    have hc : Convex ℝ {z | 0 < inner ℝ y z} :=
      convex_halfSpace_gt (innerSL ℝ y).toLinearMap.isLinear 0
    have h := convexHull_min (by rintro _ ⟨i,rfl⟩; exact hpos i) hc hX
    simp at h
  have hme : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have he i : (draws μ n).real ((Function.eval i) ⁻¹' S) = μ.real S :=
    (measurePreserving_eval (fun _ => μ) i).measureReal_preimage hme.nullMeasurableSet
  apply (measureReal_mono hsub).trans
  apply (measureReal_iUnion_fintype_le _).trans_eq
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,S]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem hit_compl {n : ℕ} [NeZero n] : hit (E:=E) n = (miss n)ᶜ := by
  ext X
  rw [mem_compl_iff]
  change (0:E) ∈ convexHull ℝ (range X) ↔ ¬0 < distance X
  simp [distance_pos_iff]

/-- The median is the least natural sample count with hit probability at
least one half. The depth can be an infimum over unattained directions. -/
theorem median_bounds [FiniteDimensional ℝ E] (μ : Measure E) [IsProbabilityMeasure μ]
    (hd : 2 ≤ Module.finrank ℝ E) (hα : 0 < depth μ) :
    ∃ N : ℕ, IsLeast {k : ℕ | 1/2 ≤ (draws μ k).real (hit k)} N ∧
      1/(2*depth μ) ≤ (N:ℝ) ∧ (N:ℝ) ≤ (3*(Module.finrank ℝ E:ℝ)+1)/depth μ := by
  classical
  let d := (Module.finrank ℝ E:ℝ)
  let α := depth μ
  have hd' : 2 ≤ d := by unfold d; exact_mod_cast hd
  have ha : 0<α := hα
  have ha1 : α ≤ 1 := by simpa only [inner_zero_left,le_refl,ofPred_true,probReal_univ] using depth_le μ 0
  let k := ⌈3*d/α⌉₊
  have hraw : 0<3*d/α := div_pos (by linarith) ha
  have hk : 3*d/α ≤ (k:ℝ) := Nat.le_ceil _
  have hkpos : 0 < k := Nat.cast_pos.mp (hraw.trans_le hk)
  let : NeZero k := ⟨hkpos.ne'⟩
  have hprob := miss_bound μ (fun y _ => depth_le μ y) (n:=k)
  have hkhit : 1/2 ≤ (draws μ k).real (hit k) := by
    rw [hit_compl,measureReal_compl (measurable_miss _),probReal_univ]
    change ((k+1:ℕ):ℝ)*α*(draws μ k).real (miss k) ≤ d+1 at hprob
    push_cast at hprob
    have hka := (div_le_iff₀ ha).mp hk
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left (show 1/2 < (draws μ k).real (miss k) by linarith)
      (mul_pos (show 0<(k:ℝ)+1 by positivity) ha)]
  let P := fun j => 1/2 ≤ (draws μ j).real (hit j)
  have hex : ∃ j, P j := ⟨k,hkhit⟩
  let N := Nat.find hex
  have hN : P N := Nat.find_spec hex
  have hmin : IsLeast {j | P j} N := ⟨hN, fun j hj => Nat.find_min' hex hj⟩
  refine ⟨N,hmin,?_,?_⟩
  · have hm := hN.trans (hit_le_one_sample μ N 0)
    have hN0 : 0 < (N:ℝ) := by
      by_contra! h
      have hn : (N:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
      rw [hn,zero_mul] at hm
      linarith
    have hs : (1/2)/(N:ℝ) ≤ depth μ := by
      apply le_csInf (range_nonempty _)
      rintro p ⟨y,rfl⟩
      apply (div_le_iff₀ hN0).mpr
      simpa only [mul_comm] using hN.trans (hit_le_one_sample μ N y)
    have ht := (div_le_iff₀ hN0).mp hs
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · have hk' : (k:ℝ) < 3*d/α + 1 := Nat.ceil_lt_add_one hraw.le
    have hn : (N:ℝ) ≤ k := by exact_mod_cast (hmin.2 (show k ∈ {j | P j} from hkhit))
    apply hn.trans (hk'.le.trans ?_)
    apply (le_div_iff₀ ha).mpr
    rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul]
    linarith

end
end MuonOutlier.SampleHull
