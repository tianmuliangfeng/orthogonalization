import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Matrix tests in Appendix B.1. Full ordered pairs of indices give a
coordinate system without choosing a basis of the symmetric matrices. -/
namespace MuonOutlier.MatrixTests

open MeasureTheory Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}
abbrev Coordinates (n : ℕ) := (Fin n × Fin n) → ℝ
abbrev Test (n : ℕ) := Coordinates n →L[ℝ] ℝ

def asTuple (C : Matrix (Fin n) (Fin n) ℝ) : Coordinates n := fun k => C k.1 k.2

def projector (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => v i * v j)

def coefficient (L : Test n) (i j : Fin n) : ℝ := L (Pi.single (i,j) 1)

def symmetricTest (L : Test n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => (coefficient L i j + coefficient L j i) / 2)

theorem symmetricTest_isSymm (L : Test n) : (symmetricTest L).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [symmetricTest, add_comm]

theorem projector_isSymm (v : Fin n → ℝ) : (projector v).IsSymm := by
  exact Matrix.IsSymm.ext (fun i j => mul_comm (v j) (v i))

/-- Expanding the functional in the coordinate basis yields its coefficients. -/
theorem expand_functional (L : Test n) (x : Coordinates n) :
    L x = ∑ i, ∑ j, coefficient L i j * x (i,j) := by
  have hx : x = ∑ k, (x k) • (Pi.single k (1:ℝ) : Coordinates n) := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- Symmetrization does not change evaluation on a symmetric target. -/
theorem evaluate_target (L : Test n) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm) :
    L (asTuple C) = Matrix.trace ((symmetricTest L) * C) := by
  rw [expand_functional]
  change (∑ i, ∑ j, coefficient L i j * C i j) =
    ∑ i, ∑ j, ((coefficient L i j + coefficient L j i) / 2) * C j i
  have swap : (∑ i, ∑ j, coefficient L j i * C i j) =
      ∑ i, ∑ j, coefficient L i j * C i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => congrArg (_ * ·) (hC.apply i j))
  calc
    _ = ((∑ i, ∑ j, coefficient L i j * C i j) +
        (∑ i, ∑ j, coefficient L j i * C i j)) / 2 := by rw [swap]; ring
    _ = _ := by
      simp only [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hC.apply i j]
      ring

theorem evaluate_projector (L : Test n) (v : Fin n → ℝ) :
    L (asTuple (projector v)) = dotProduct v ((symmetricTest L).mulVec v) := by
  rw [evaluate_target _ _ (projector_isSymm v)]
  change (∑ i, ∑ j, symmetricTest L i j * (v j * v i)) =
    ∑ i, v i * ∑ j, symmetricTest L i j * v j
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- Every functional halfspace at the target and the random projector is
exactly a symmetric matrix halfspace in the manuscript. -/
theorem halfspace_event {Ω : Type*} (v : Ω → Fin n → ℝ) (L : Test n)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm) :
    {ω | L (asTuple C) ≤ L (asTuple (projector (v ω)))} =
    {ω | Matrix.trace (symmetricTest L * C) ≤ dotProduct (v ω) ((symmetricTest L).mulVec (v ω))} := by
  ext ω
  simp only [Set.mem_ofPred_eq, evaluate_target L C hC, evaluate_projector]

theorem halfspace_tests {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) (v : Ω → Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm) (p : ENNReal)
    (h : ∀ D : Matrix (Fin n) (Fin n) ℝ, D.IsSymm →
      p ≤ σ {ω | Matrix.trace (D * C) ≤ dotProduct (v ω) (D.mulVec (v ω))}) :
    ∀ L : Test n, p ≤ σ {ω | L (asTuple C) ≤ L (asTuple (projector (v ω)))} := by
  intro L
  rw [halfspace_event _ _ _ hC]
  exact h _ (symmetricTest_isSymm L)

end
end MuonOutlier.MatrixTests
