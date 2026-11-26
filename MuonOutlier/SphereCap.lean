import MuonOutlier.SphereGain
import MuonOutlier.Moments
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Boundary cases for the density cap on the normalized uniform sphere. -/

namespace MuonOutlier.SphereCap

open MeasureTheory SphereGain
open scoped Pointwise ENNReal

noncomputable section

variable {n : ℕ}

/-- Coning the spherical section of a proper linear subspace stays in that
subspace. The cone formula transfers its zero ambient volume to the sphere. -/
theorem uniformSphere_subspace_null (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hS : S ≠ ⊤) :
    uniformSphere n {z : Direction n | z.val ∈ S} = 0 := by
  have hm : MeasurableSet {z : Direction n | z.val ∈ S} :=
    (S.closed_of_finiteDimensional.measurableSet).preimage continuous_subtype_val.measurable
  have hsub : Set.Ioo (0:ℝ) 1 • (Subtype.val '' {z : Direction n | z.val ∈ S}) ⊆
      (S : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro y ⟨r, _, _, ⟨z, hz, rfl⟩, rfl⟩
    exact S.smul_mem r hz
  have hv := measure_mono_null hsub (Measure.addHaar_submodule volume S hS)
  have hsurface : surface n {z : Direction n | z.val ∈ S} = 0 := by
    rw [surface, Measure.toSphere_apply' _ hm, hv, mul_zero]
  rw [uniformSphere, Measure.smul_apply, hsurface, smul_zero]

/-- Each individual coordinate is nonzero almost surely, also in width one. -/
theorem coord_ne_zero_ae (i : Fin n) : ∀ᵐ z ∂uniformSphere n, coord i z ≠ 0 := by
  let S := LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) i)
  have hS : S ≠ ⊤ := by
    intro htop
    have h : EuclideanSpace.single i (1:ℝ) ∈ S := htop ▸ Submodule.mem_top
    change (EuclideanSpace.single i (1:ℝ)) i = 0 at h
    simp [EuclideanSpace.single] at h
  rw [ae_iff]
  simpa [coord, S] using uniformSphere_subspace_null S hS

/-- The reference second moment I/n is realized at the least possible cap,
one, by the constant density. -/
theorem uniformSphere_flat_cap [NeZero n] :
    Moments.cap (uniformSphere n) (fun z i => coord i z)
      ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  apply Moments.cap_reference
  · intro i j
    exact ((coord_continuous i).mul (coord_continuous j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro i j
    rw [isotropic_of_rotationInvariant _ uniformSphere_rotationInvariant i j]
    by_cases h : i = j <;> simp [h]

/-- A target with a null diagonal entry in its singular basis is infeasible
at every finite cap for the canonical spherical input law. -/
theorem uniformSphere_cap_of_zero_diagonal (C : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (hC : C i i = 0) :
    Moments.cap (uniformSphere n) (fun z j => coord j z) C = ⊤ :=
  Moments.cap_top_of_zero_diagonal i hC (coord_ne_zero_ae i)

end
end MuonOutlier.SphereCap
