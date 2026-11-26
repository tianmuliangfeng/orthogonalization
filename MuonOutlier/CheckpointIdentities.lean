import MuonOutlier.DirectionalLaws

/-! Exact finite-step diagnostics in Section 5 and Appendix L. -/
namespace MuonOutlier.CheckpointIdentities
open MeasureTheory MatrixBlockObjective
open scoped BigOperators
noncomputable section

section Radial
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def radialLoss (μ : Measure X) (H : ℝ → ℝ) (g : (X →L[ℝ] Y) →ₗ[ℝ] ℝ)
    (D : X →L[ℝ] Y) := (∫ x, H ‖D x‖ ∂μ) - g D
def evenLoss (L : (X →L[ℝ] Y) → ℝ) (D : X →L[ℝ] Y) (t : ℝ) :=
  (L (t • D) + L ((-t) • D))/2 - L 0

theorem even_radial (μ : Measure X) [IsProbabilityMeasure μ] (H : ℝ → ℝ)
    (g : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (D : X →L[ℝ] Y) (t : ℝ) :
    evenLoss (radialLoss μ H g) D t = (∫ x, H (|t| * ‖D x‖) ∂μ) - H 0 := by
  simp [evenLoss,radialLoss,norm_smul]

theorem rotation_prediction (μ : Measure X) [IsProbabilityMeasure μ] (H : ℝ → ℝ)
    (g : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (D : X →L[ℝ] Y) (O : Y ≃ₗᵢ[ℝ] Y) (t : ℝ) :
    (∀ x, ‖(O.toContinuousLinearEquiv.toContinuousLinearMap.comp D) x‖ = ‖D x‖) ∧
    evenLoss (radialLoss μ H g) (O.toContinuousLinearEquiv.toContinuousLinearMap.comp D) t -
      evenLoss (radialLoss μ H g) D t = 0 := by
  simp [even_radial]

theorem shared_prediction_error (a b p : ℝ) : |a-b|/2 ≤ max |a-p| |b-p| := by
  have h := abs_add_le (a-p) (p-b)
  rw [show a-p+(p-b)=a-b by ring,abs_sub_comm p b] at h
  linarith [le_max_left |a-p| |b-p|,le_max_right |a-p| |b-p|]
end Radial

/-- The block mean preserves the restricted linear score exactly in the
right singular coordinates, including for an arbitrary finite partition. -/
theorem means_preserve_gain {J : Type*} [Fintype J] {k : J → ℕ} (hk : ∀ j, 0<k j)
    (σ : (Σ j, Fin (k j)) → ℝ) (d : J → ℝ) :
    (∑ i : Σ j, Fin (k j), σ i * d i.1) =
      ∑ j, (k j:ℝ) * ((∑ i, σ ⟨j,i⟩)/(k j:ℝ)) * d j := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ y, σ ⟨j,y⟩ * d j) = _
  rw [←Finset.sum_mul]
  field_simp [(Nat.cast_pos.mpr (hk j) : (0:ℝ)<k j).ne']

/-- The two mean bands of equal size have their prescribed Frobenius norm
after normalization, including when one of the two means is zero. -/
theorem normalized_two_bands (k : ℕ) (a b : ℝ) (h : 0 < a^2+b^2) :
    let α := Real.sqrt (2/(a^2+b^2))
    (∑ i : Fin 2 × Fin k, (α*(if i.1 = 0 then a else b))^2) = 2*k := by
  dsimp only
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,mul_pow,nsmul_eq_mul]
  field_simp [h.ne']
  simp only [Real.sq_sqrt h.le,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

theorem paired_gain_remainders (baseline after₁ after₂ linear₁ linear₂ : ℝ) :
    let remainder₁ := after₁ - baseline + linear₁
    let remainder₂ := after₂ - baseline + linear₂
    (baseline-after₂) - (baseline-after₁) = after₁-after₂ ∧
      after₁-after₂ = (linear₂-linear₁)-(remainder₂-remainder₁) := by
  dsimp only
  constructor <;> ring

section Sample
variable {n : ℕ} {A Y : Type*} [Fintype A] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
def sampleEnergy (xs : A → Input (Fin n)) (d : Fin n → ℝ) :=
  ∑ a, ∑ i, d i ^ 2 * (xs a i)^2

theorem frame_energy (xs : A → Input (Fin n)) (P : Fin n → Y) (hP : Orthonormal ℝ P) (d : Fin n → ℝ) :
    (∑ a, ‖act (fun i => d i • P i) (xs a)‖^2) = sampleEnergy xs d := by
  simp only [sampleEnergy,frame_norm_sq _ hP,mul_pow,mul_comm]

/-- RMS displacement ratio of the Frobenius-normalized two-band candidate
to polar on an arbitrary finite sample expressed in the right singular basis.
The equal band sizes give the common normalization √(2/(a²+b²)). -/
theorem two_band_rms (xs : A → Input (Fin n)) (P : Fin n → Y) (hP : Orthonormal ℝ P)
    (upper : Fin n → Bool) (a b : ℝ) (hab : 0<a^2+b^2)
    (hE : 0 < sampleEnergy xs (fun _=>1)) :
    let E := sampleEnergy xs (fun _=>1)
    let U := sampleEnergy xs (fun i=>if upper i then 1 else 0)
    let p := U/E
    let α := Real.sqrt (2/(a^2+b^2))
    let d := fun i => α * (if upper i then a else b)
    Real.sqrt ((∑ t, ‖act (fun i => d i • P i) (xs t)‖^2)/(∑ t, ‖act P (xs t)‖^2)) =
      Real.sqrt (2*(p*a^2+(1-p)*b^2)/(a^2+b^2)) := by
  dsimp only
  have hp : (∑ t, ‖act P (xs t)‖^2) = sampleEnergy xs (fun _=>1) := by
    simpa only [one_smul] using frame_energy xs P hP (fun _=>1)
  rw [frame_energy xs P hP,hp]
  let E := sampleEnergy xs (fun _=>1)
  let U := sampleEnergy xs (fun i=>if upper i then 1 else 0)
  let α := Real.sqrt (2/(a^2+b^2))
  have hα : α^2 = 2/(a^2+b^2) := Real.sq_sqrt (by positivity)
  have hs : sampleEnergy xs (fun i=>α * (if upper i then a else b)) =
      α^2*(a^2*U+b^2*(E-U)) := by
    simp only [sampleEnergy,E,U,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : upper i <;> simp [h] <;> ring
  change Real.sqrt (sampleEnergy xs (fun i=>α*(if upper i then a else b))/E) =
    Real.sqrt (2*(U/E*a^2+(1-U/E)*b^2)/(a^2+b^2))
  rw [hs,hα]
  congr 1
  field_simp [hab.ne',show E≠0 from hE.ne']
end Sample

end
end MuonOutlier.CheckpointIdentities
