import MuonOutlier.ModerateUpper

/-! Finite-width spectral stability in Appendix I. The profile coordinates are
the singular values multiplied by the input width. -/
namespace MuonOutlier.SpectralStability
open MeasureTheory ProbabilityTheory Real GaussianDirection SpectralBlockLaw SpectralSequence
open SpectralMatrixLimit MatchedMatrix MatrixBlockObjective BlockSymmetry BlockDual Moderate
open scoped BigOperators
noncomputable section

def rms {n : ℕ} (x : Fin n → ℝ) : ℝ := sqrt ((∑ i, x i ^ 2) / n)

def pairing {n : ℕ} (a x : Fin n → ℝ) : ℝ := (∑ i, a i * x i) / n

theorem pairing_le {n : ℕ} (hn : 0 < n) (a x : Fin n → ℝ) :
    pairing a x ≤ rms a * rms x := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs (y : Fin n → ℝ) : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a x
  have H' : (∑ i, a i * x i) ≤ sqrt (∑ i, a i^2) * sqrt (∑ i, x i^2) := by
    have S : (sqrt (∑ i, a i^2) * sqrt (∑ i, x i^2))^2 = (∑ i, a i^2)*(∑ i, x i^2) := by
      rw [mul_pow, sq_sqrt (hs a), sq_sqrt (hs x)]
    have P := mul_nonneg (sqrt_nonneg (∑ i, a i^2)) (sqrt_nonneg (∑ i, x i^2))
    nlinarith
  unfold rms pairing
  rw [sqrt_div' _ hp.le,sqrt_div' _ hp.le, div_mul_div_comm, ← sq, sq_sqrt hp.le]
  exact div_le_div_of_nonneg_right H' hp.le

def singles (n : ℕ) : Layout (Fin n) n where
  size := fun _ => 1
  index := { toFun := fun i => i.1, invFun := fun i => ⟨i,0⟩,
             left_inv := fun ⟨i,j⟩ => by have h : (0 : Fin 1) = j := Subsingleton.elim _ _; cases h; rfl,
             right_inv := fun _ => rfl }
  level := fun _ => 0
  level_nonneg := fun _ => le_rfl

theorem chi_one : meanRadius 1 = sqrt (2/π) := by
  rw [meanRadius_gamma (by decide : 0 < 1)]
  norm_num [Real.Gamma_one_half_eq,Real.sqrt_div, Real.Gamma_one]

theorem rms_single {m : ℕ} (x : Fin (m+1) → ℝ) :
    blockRMS (singles (m+1)) x = rms x := by
  unfold blockRMS energy rms
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [fraction,singles,div_eq_inv_mul]

/-- Lower bounds for the expected displacement of a diagonal update in the
Haar sphere and Gaussian input laws with the same numerical constant. -/
theorem mean_bounds {m : ℕ} (x : Fin (m+1) → ℝ) :
    let A := diagBy id x
    rms x * sqrt (2/π) ≤ ∫ g, (sqrt (m+1:ℕ))⁻¹ * ‖squareAct A g‖ ∂stdGaussian (Space m) ∧
    rms x * sqrt (2/π) ≤ ∫ g, ‖squareAct A g‖ ∂ambientSphere (m+1) := by
  let L := singles (m+1)
  let A := diagBy (id : Fin (m+1) → _) x
  let q := ShellMatrix.update (columns A)
  have hq (g) : q g = squareAct A g := by rw [squareAct_columns]; exact ShellMatrix.update_apply _ _
  have H := gaussian_displacement_mean L (fun _ => Nat.zero_lt_one) x (meanRadius 1) (fun _ => le_rfl)
  rw [rms_single, chi_one] at H
  change rms x * sqrt (2/π) ≤ ∫ g, (sqrt (m+1:ℕ))⁻¹ * ‖squareAct A g‖ ∂stdGaussian (Space m) at H
  have hρ : meanRadius (m+1) ≤ 1 := (RadialMoments.gaussian_mean_bounds _ (Nat.succ_pos m)).2
  have T := gaussian_norm_mean_eq q
  simp_rw [hq] at T
  refine ⟨H, (H.trans_eq T).trans ?_⟩
  exact mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hρ

end
end MuonOutlier.SpectralStability
