import MuonOutlier.SphereCap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Appendix J. Write the compact polar map as the orthogonal projection onto
the active right singular subspace followed by a length-preserving map to
the output. This description allows rectangular maps and arbitrary choices
of orthonormal singular bases. -/

namespace MuonOutlier.RankDeficient

open MeasureTheory Filter SphereGain
open scoped Topology

noncomputable section

variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
abbrev Input (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Update (n : ℕ) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  Input n →L[ℝ] Y

def compactPolar (S : Submodule ℝ (Input n)) (U : S →ₗᵢ[ℝ] Y) : Update n Y :=
  U.toContinuousLinearMap.comp S.orthogonalProjectionOnto

/-- A proper right singular subspace misses a uniform sphere draw almost surely. -/
theorem displacement_lt_one (S : Submodule ℝ (Input n)) (hS : S ≠ ⊤) (U : S →ₗᵢ[ℝ] Y) :
    ∀ᵐ z ∂uniformSphere n, ‖compactPolar S U z.val‖ < 1 := by
  have hnull : ∀ᵐ z ∂uniformSphere n, z.val ∉ S := by
    rw [ae_iff]
    simpa using SphereCap.uniformSphere_subspace_null S hS
  filter_upwards [hnull] with z hz
  have hn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hp : ‖compactPolar S U z.val‖ = ‖S.starProjection z.val‖ := by
    change ‖U (S.orthogonalProjectionOnto z.val)‖ = _
    rw [U.norm_map]
    rfl
  rw [hp, ← hn]
  exact lt_of_le_of_ne (S.norm_starProjection_apply_le _)
    (fun he => hz ((S.mem_iff_norm_starProjection _).mpr he))

def hinge (c : ℝ) (Q : Update n Y) (z : Direction n) : ℝ := max (‖Q z.val‖ - c) 0

/-- The expected hinge, before multiplying by the (finite) right slope. -/
def expectedHinge (c : ℝ) (Q : Update n Y) : ℝ :=
  ∫ z, hinge c Q z ∂uniformSphere n

theorem hinge_lipschitz (c : ℝ) (z : Direction n) :
    LipschitzWith 1 (fun Q : Update n Y => hinge c Q z) := by
  apply LipschitzWith.max_const
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro A B
  rw [NNReal.coe_one, one_mul, sub_sub_sub_cancel_right, Real.norm_eq_abs]
  calc
    |‖A z.val‖ - ‖B z.val‖| ≤ ‖A z.val - B z.val‖ := abs_norm_sub_norm_le _ _
    _ ≤ ‖A - B‖ * ‖z.val‖ := (A - B).le_opNorm _
    _ = _ := by rw [mem_sphere_zero_iff_norm.mp z.property, mul_one]

/-- Every matrix direction has zero first-order expected penalty at the
prescribed compact polar step; the conclusion is a Fréchet derivative. -/
theorem expectedHinge_derivative [NeZero n] (S : Submodule ℝ (Input n)) (hS : S ≠ ⊤)
    (U : S →ₗᵢ[ℝ] Y) {c : ℝ} (hc : 0 < c) :
    HasFDerivAt (𝕜 := ℝ) (expectedHinge (Y := Y) c) 0 (c • compactPolar S U) := by
  let P := compactPolar S U
  have cont (Q : Update n Y) : Continuous (hinge c Q) := by unfold hinge; fun_prop
  have hint : Integrable (hinge c (c • P)) (uniformSphere n) :=
    (cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : ∀ᵐ z ∂uniformSphere n,
      HasFDerivAt (𝕜 := ℝ) (fun Q : Update n Y => hinge c Q z) 0 (c • P) := by
    filter_upwards [displacement_lt_one S hS U] with z hz
    have ht : ‖(c • P) z.val‖ < c := by
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      simpa using mul_lt_mul_of_pos_left hz hc
    have hQ : Continuous (fun Q : Update n Y => ‖Q z.val‖) := by fun_prop
    apply (hasFDerivAt_const (0 : ℝ) (c • P)).congr_of_eventuallyEq
    filter_upwards [hQ.continuousAt.eventually (gt_mem_nhds ht)] with Q hcut
    exact max_eq_right (sub_nonpos.mpr hcut.le)
  have result := hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := uniformSphere n) (𝕜 := ℝ) (s := Set.univ) (x₀ := c • P)
    (F := hinge c) (F' := fun _ => (0 : Update n Y →L[ℝ] ℝ))
    (bound := fun _ => (1 : ℝ)) Filter.univ_mem
    (Eventually.of_forall fun Q => (cont Q).aestronglyMeasurable) hint aestronglyMeasurable_const
    (Eventually.of_forall fun z => by
      simpa using ((hinge_lipschitz (Y := Y) c z).lipschitzOnWith (s := Set.univ)))
    (integrable_const _) hd
  simpa only [expectedHinge, P, integral_zero] using! result.2

/-- The linear functional L acts by Frobenius pairing with the gradient in
Euclidean matrix coordinates. -/
def objective (L : Update n Y →L[ℝ] ℝ) (B c : ℝ) (Q : Update n Y) : ℝ :=
  B * expectedHinge c Q - L Q

theorem objective_derivative [NeZero n] (S : Submodule ℝ (Input n)) (hS : S ≠ ⊤)
    (U : S →ₗᵢ[ℝ] Y) (L : Update n Y →L[ℝ] ℝ) (B : ℝ) {c : ℝ} (hc : 0 < c) :
    HasFDerivAt (objective L B c) (-L) (c • compactPolar S U) := by
  have h := ((expectedHinge_derivative S hS U hc).const_smul B).sub L.hasFDerivAt
  simpa only [objective, Pi.sub_def, Pi.smul_def, smul_eq_mul, smul_zero, zero_sub] using! h

/-- Strict suboptimality of the prescribed compact polar update. -/
theorem prescribed_step_suboptimal [NeZero n] (S : Submodule ℝ (Input n)) (hS : S ≠ ⊤)
    (U : S →ₗᵢ[ℝ] Y) (L : Update n Y →L[ℝ] ℝ) (hL : L ≠ 0) (B : ℝ) {c : ℝ}
    (hc : 0 < c) :
    ∃ Q : Update n Y, objective L B c Q < objective L B c (c • compactPolar S U) := by
  by_contra! hall
  have hm : IsLocalMin (objective L B c) (c • compactPolar S U) :=
    Eventually.of_forall hall
  exact hL (neg_eq_zero.mp (hm.hasFDerivAt_eq_zero (objective_derivative S hS U L B hc)))

/-- In the application, `L(P)` is the sum of the nonzero singular values.
Its positivity gives a strictly improving step even on the same ray. -/
theorem larger_ray_step_improves [NeZero n] (S : Submodule ℝ (Input n)) (hS : S ≠ ⊤)
    (U : S →ₗᵢ[ℝ] Y) (L : Update n Y →L[ℝ] ℝ) (hL : 0 < L (compactPolar S U))
    (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ t > c, objective L B c (t • compactPolar S U) < objective L B c (c • compactPolar S U) := by
  let P := compactPolar S U
  let f := fun t : ℝ => objective L B c (t • P)
  have hline : HasDerivAt (fun t : ℝ => t • P) P c := by
    simpa only [id_eq, one_smul] using! (hasDerivAt_id c).smul_const P
  have hd : HasDerivAt f (-L P) c := by
    exact (objective_derivative S hS U L B hc).comp_hasDerivAt c hline
  have hs := ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2).eventually
    (gt_mem_nhds (neg_lt_zero.mpr hL))
  have ht : ∀ᶠ t in 𝓝[>] c, c < t := self_mem_nhdsWithin
  obtain ⟨t, hgt, hneg⟩ := (ht.and hs).exists
  exact ⟨t, hgt, (slope_neg_iff_of_le hgt.le).mp hneg⟩

end
end MuonOutlier.RankDeficient
