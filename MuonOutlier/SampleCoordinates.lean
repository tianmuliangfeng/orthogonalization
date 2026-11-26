import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Independent coordinates on trace-zero symmetric matrices. -/
namespace MuonOutlier.SampleCoordinates
open Matrix Set WithLp
open scoped BigOperators
noncomputable section

abbrev Mat (m : ℕ) := Matrix (Fin (m+1)) (Fin (m+1)) ℝ
abbrev Above (m : ℕ) := {p : Fin (m+1) × Fin (m+1) // p.1 < p.2}
abbrev Index (m : ℕ) := Fin m ⊕ Above m
abbrev Coords (m : ℕ) := EuclideanSpace ℝ (Index m)

def encode (m : ℕ) : Mat m →ₗ[ℝ] Coords m where
  toFun A := toLp 2 (Sum.elim (fun i : Fin m => A i.castSucc i.castSucc)
    (fun p : Above m => A p.val.1 p.val.2))
  map_add' A B := by ext (i|p) <;> rfl
  map_smul' t A := by ext (i|p) <;> rfl

def entry {m : ℕ} (i j : Fin (m+1)) : Coords m →ₗ[ℝ] ℝ :=
  if h : i < j then EuclideanSpace.projₗ (Sum.inr ⟨(i,j),h⟩ : Index m)
  else if h' : j < i then EuclideanSpace.projₗ (Sum.inr ⟨(j,i),h'⟩ : Index m)
  else if hi : i ≠ Fin.last m then EuclideanSpace.projₗ (Sum.inl (i.castPred hi) : Index m)
  else - ∑ k : Fin m, EuclideanSpace.projₗ (Sum.inl k : Index m)

def decode (m : ℕ) : Coords m →ₗ[ℝ] Mat m where
  toFun x i j := entry i j x
  map_add' x y := by ext i j; exact (entry i j).map_add x y
  map_smul' t x := by ext i j; exact (entry i j).map_smul t x

theorem decode_encode {m : ℕ} (A : Mat m) (hA : A.IsSymm) (htr : A.trace=0) :
    decode m (encode m A) = A := by
  ext i j
  change entry i j (encode m A) = A i j
  rcases lt_trichotomy i j with hij|rfl|hji
  · simp only [entry,dite_eq_left hij]; rfl
  · by_cases hi : i = Fin.last m
    · subst i
      simp only [entry,lt_irrefl,ne_eq,not_true_eq_false,dite_false,LinearMap.neg_apply,
        LinearMap.sum_apply]
      change -(∑ k : Fin m, A k.castSucc k.castSucc) = A (Fin.last m) (Fin.last m)
      unfold Matrix.trace at htr
      rw [Fin.sum_univ_castSucc] at htr
      change (∑ k : Fin m,A k.castSucc k.castSucc)+A (Fin.last m) (Fin.last m)=0 at htr
      linarith
    · simp only [entry,lt_irrefl,dite_false,dite_eq_left hi]
      change A (i.castPred hi).castSucc (i.castPred hi).castSucc = A i i
      rw [Fin.castSucc_castPred]
  · simp only [entry,dite_eq_right (not_lt.mpr hji.le),dite_eq_left hji]
    exact hA.apply i j

theorem finrank (m : ℕ) :
    Module.finrank ℝ (Coords m) = (m+1)*(m+2)/2 - 1 := by
  have ht : Fintype.card (Above m) = (m+1).choose 2 := by
    rw [Fintype.card_subtype]
    simpa using Fintype.card_product_filter_lt (α:=Fin (m+1))
  have h : (m+2).choose 2 = (m+1).choose 1 + (m+1).choose 2 := Nat.choose_succ_succ (m+1) 1
  rw [Nat.choose_one_right,Nat.choose_two_right,show m+2-1=m+1 by omega,mul_comm (m+2)] at h
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin m ⊕ Above m)) = _
  rw [finrank_euclideanSpace,Fintype.card_sum,Fintype.card_fin,ht]
  omega

theorem affine_hull {m : ℕ} {ι : Type*} (C : Mat m) (X : ι → Mat m)
    (hs : ∀ i, (X i-C).IsSymm) (ht : ∀ i, (X i-C).trace = 0) :
    (0 : Coords m) ∈ convexHull ℝ (range fun i => encode m (X i-C)) ↔ C ∈ convexHull ℝ (range X) := by
  let f : Mat m →ᵃ[ℝ] Coords m := (encode m).toAffineMap.comp (AffineEquiv.constVAdd ℝ (Mat m) (-C)).toAffineMap
  let g : Coords m →ᵃ[ℝ] Mat m := (AffineEquiv.constVAdd ℝ (Mat m) C).toAffineMap.comp (decode m).toAffineMap
  have hf (A : Mat m) : f A = encode m (A-C) := by change encode m (-C+A)=_; rw [sub_eq_neg_add]
  have hg (x : Coords m) : g x = C+decode m x := rfl
  constructor
  · intro h
    have he := mem_image_of_mem g h
    rw [g.image_convexHull,← Set.range_comp] at he
    have hr : (g ∘ (fun i => encode m (X i-C))) = X := by
      funext i
      rw [Function.comp_apply,hg,decode_encode _ (hs i) (ht i)]
      abel
    rw [hr,hg,map_zero,add_zero] at he
    exact he
  · intro h
    have he := mem_image_of_mem f h
    rw [f.image_convexHull,← Set.range_comp,hf,sub_self,map_zero] at he
    simpa only [Function.comp_def,hf] using he

end
end MuonOutlier.SampleCoordinates
