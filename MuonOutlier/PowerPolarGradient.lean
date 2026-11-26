import MuonOutlier.SmoothPolar
import MuonOutlier.PowerSphereScales
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The smooth power penalty cannot balance a nonscalar full-rank spectrum
at any positive polar scale. -/
namespace MuonOutlier.SmoothPolar
open MeasureTheory Real SphereGain ShellMatrix
open scoped Topology BigOperators
noncomputable section
variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local notation "U" => E n →L[ℝ] F

def gradient (P : E n →ₗᵢ[ℝ] F) (σ : Fin n → ℝ) : U →L[ℝ] ℝ :=
  ∑ i, σ i • (innerSL ℝ (cols P.toContinuousLinearMap i)).comp
    (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1:ℝ)))

theorem gradient_apply (P : E n →ₗᵢ[ℝ] F) (σ : Fin n → ℝ) (D : U) :
    gradient P σ D = ∑ i, σ i*inner ℝ (cols P.toContinuousLinearMap i) (cols D i) := by simp [gradient,cols]

theorem stationary_scalar (P : E n →ₗᵢ[ℝ] F) (σ : Fin n → ℝ) {c p B : ℝ}
    (hc : 0<c) (hp : 1<p)
    (hmin : IsLocalMin (fun Q : U => (∫ z, B*PowerSphere.profile p ‖Q z.val‖ ∂uniformSphere n)-gradient P σ Q)
      (c • P.toContinuousLinearMap)) :
    ∀ i, σ i = B*(p*(max 0 (c-1))^(p-1))/n := by
  let H := fun r => B*PowerSphere.profile p r
  have hh : HasDerivAt H (B*(p*(max 0 (c-1))^(p-1))) c := (PowerSphere.profile_derivative hp c).const_mul B
  obtain ⟨L,hL,he⟩ := expected_derivative P hc (continuous_const.mul (PowerSphere.properties hp.le).1) hh
  have h0 : L-gradient P σ=0 := hmin.hasFDerivAt_eq_zero (hL.sub (gradient P σ).hasFDerivAt)
  have hL' : L=gradient P σ := sub_eq_zero.mp h0
  intro i
  let D := update (Pi.single i (cols P.toContinuousLinearMap i))
  have hd : cols D = Pi.single i (cols P.toContinuousLinearMap i) := cols_update _
  have h := he D
  rw [hL',gradient_apply,hd] at h
  have hnorm : ‖cols P.toContinuousLinearMap i‖ = 1 := by simp [cols,PiLp.norm_single]
  simpa [Pi.single_apply,apply_ite,real_inner_self_eq_norm_sq,hnorm] using h

theorem nonscalar_not_optimal (P : E n →ₗᵢ[ℝ] F) (σ : Fin n → ℝ)
    (hne : ∃ i j, σ i ≠ σ j) {c p B : ℝ} (hc : 0<c) (hp : 1<p) :
    ¬IsLocalMin (fun Q : U => (∫ z, B*PowerSphere.profile p ‖Q z.val‖ ∂uniformSphere n)-gradient P σ Q)
      (c • P.toContinuousLinearMap) := by
  intro h
  obtain ⟨i,j,hn⟩ := hne
  have hs := stationary_scalar P σ hc hp h
  exact hn ((hs i).trans (hs j).symm)

end
end MuonOutlier.SmoothPolar
