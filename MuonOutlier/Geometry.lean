import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Deterministic steps in Appendices B and K. The sample vectors in the
empirical theorem may repeat. A linear functional of value one on all
samples and the target specializes to trace on rank-one projectors. -/
namespace MuonOutlier.Geometry

theorem common_moment_of_directional_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} {C : E} (hconv : Convex ℝ M) (hclosed : IsClosed M)
    (hwitness : ∀ f : E →L[ℝ] ℝ, ∃ Y ∈ M, f C ≤ f Y) : C ∈ M := by
  by_contra h
  obtain ⟨f, a, hM, hC⟩ := geometric_hahn_banach_closed_point hconv hclosed h
  obtain ⟨Y, hY, hCY⟩ := hwitness f
  exact (not_lt_of_ge hCY) ((hM Y hY).trans hC)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}

/-- A fixed sample and a specified cap B. Dividing a density by N gives its convex weight. -/
def EmpiricalFeasible (X : Fin N → E) (C : E) (B : ℝ) : Prop :=
  ∃ h : Fin N → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ B) ∧
    ∑ i, (h i / (N : ℝ)) • X i = C

theorem empirical_weights (hN : 0 < N) (X : Fin N → E) (C : E) (B : ℝ)
    (tr : E →ₗ[ℝ] ℝ) (hX : ∀ i, tr (X i) = 1) (hC : tr C = 1) :
    EmpiricalFeasible X C B ↔ ∃ w : Fin N → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ B / N) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • X i = C := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨h, hcap, hm⟩
    refine ⟨fun i => h i / N, fun i => ⟨div_nonneg (hcap i).1 hpos.le,
      (div_le_div_iff_of_pos_right hpos).2 (hcap i).2⟩, ?_, hm⟩
    simpa [map_sum, hX, hC] using congrArg tr hm
  · rintro ⟨w, hw, _, hm⟩
    refine ⟨fun i => w i * N, fun i => ⟨mul_nonneg (hw i).1 hpos.le,
      (le_div_iff₀ hpos).1 (hw i).2⟩, ?_⟩
    simpa [hpos.ne'] using hm

theorem empirical_hull (hN : 0 < N) (X : Fin N → E) (C : E)
    (tr : E →ₗ[ℝ] ℝ) (hX : ∀ i, tr (X i) = 1) (hC : tr C = 1) :
    EmpiricalFeasible X C N ↔ C ∈ convexHull ℝ (Set.range X) := by
  classical
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [empirical_weights hN X C N tr hX hC, div_self hn]
  constructor
  · rintro ⟨w, hw, hsum, htarget⟩
    apply mem_convexHull_of_exists_fintype w X (fun i => (hw i).1) hsum
        (fun i => Set.mem_range_self i) htarget
  · intro h
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s, w, hnonneg, hsum, htarget⟩ := h
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at htarget
    let W : Fin N → ℝ := fun i => if i ∈ s then w i else 0
    have Wnonneg (i) : 0 ≤ W i := by
      by_cases hi : i ∈ s <;> simp [W, hi, hnonneg]
    have Wsum : ∑ i, W i = 1 := by simpa [W, Finset.sum_ite_mem] using hsum
    refine ⟨W, fun i => ⟨Wnonneg i, ?_⟩, Wsum, ?_⟩
    · rw [← Wsum]
      exact Finset.single_le_sum (fun j _ => Wnonneg j) (Finset.mem_univ i)
    · simpa [W, ite_smul, Finset.sum_ite_mem] using htarget

/-- The logarithmic conclusion of K.1 given its two explicit probabilistic inputs. -/
theorem median_log_bounds {D U α d m : ℝ} (hU : 0 < U) (hd : 0 ≤ d)
    (hdepth₁ : Real.exp (-D) / U ≤ α) (hdepth₂ : α ≤ Real.exp (-D))
    (hprob₁ : 1 / (2 * α) ≤ m) (hprob₂ : m ≤ (3*d+1)/α) :
    D - Real.log 2 ≤ Real.log m ∧ Real.log m ≤ D + Real.log ((3*d+1)*U) := by
  have ha := lt_of_lt_of_le (div_pos (Real.exp_pos _) hU) hdepth₁
  have he := Real.exp_pos D
  have h₁ : Real.exp D / 2 ≤ m := by
    apply le_trans _ hprob₁
    rw [le_div_iff₀ (by positivity : 0 < 2 * α)]
    rw [Real.exp_neg] at hdepth₂
    rw [← one_div] at hdepth₂
    have h := (le_div_iff₀ he).1 hdepth₂
    nlinarith
  have hd' : 0 < 3*d+1 := by linarith
  have h₂ : m ≤ Real.exp D * ((3*d+1)*U) := by
    apply hprob₂.trans
    rw [div_le_iff₀ ha]
    rw [div_le_iff₀ hU, Real.exp_neg] at hdepth₁
    rw [← one_div] at hdepth₁
    have h : 1 ≤ α * U * Real.exp D := (div_le_iff₀ he).1 hdepth₁
    nlinarith [mul_le_mul_of_nonneg_left h hd'.le]
  constructor
  · simpa [Real.log_div he.ne' (by norm_num : (2:ℝ) ≠ 0)] using
      Real.log_le_log (div_pos he (by norm_num)) h₁
  · simpa only [Real.log_mul he.ne' (mul_pos hd' hU).ne', Real.log_exp] using
      Real.log_le_log ((div_pos he (by norm_num : (0:ℝ)<2)).trans_le h₁) h₂

end MuonOutlier.Geometry
