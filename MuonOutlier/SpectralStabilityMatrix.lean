import MuonOutlier.SpectralStabilityValue

/-! The bound in (gain-stability) for all rectangular updates, for each
of the two input distributions. -/
namespace MuonOutlier.SpectralStability
open MeasureTheory ProbabilityTheory Real MatrixBlockObjective BlockSymmetry GaussianDirection
open scoped BigOperators
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def matrixValue (μ : Measure (Input (Fin n))) (s B : ℝ) (a : Fin n → ℝ) (P : Fin n → F) : EReal :=
  ⨆ Q : Fin n → F, ((-rectLoss μ s B (fun i => a i/n) P Q : ℝ):EReal)

def charge (μ : Measure (Input (Fin n))) (s : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ g, hinge s ‖squareAct (diagBy id x) g‖ ∂μ

theorem matrix_eq_value (μ : Measure (Input (Fin n))) [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (hr : Invariant μ) {s B : ℝ} (hs : 0≤s) (hB : 0≤B)
    {a : Fin n → ℝ} (ha : ∀ i, 0≤a i) (P : Fin n → F) (hP : Orthonormal ℝ P) :
    matrixValue μ s B a P = value a B (charge μ s) := by
  have h := optimized_gain_eq_block μ hi hr s B hs hB id (fun i => a i/n)
    (fun i => div_nonneg (ha i) (Nat.cast_nonneg _)) P hP
  apply h.trans
  unfold value
  apply iSup_congr
  intro x
  congr 1
  simp only [squareLoss,score,charge,pairing,Function.comp_apply,id_eq,diagBy,ite_true,neg_sub,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem matrix_stability (hn : 0<n) (μ : Measure (Input (Fin n))) [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (hr : Invariant μ) {s B : ℝ} (hs : 0≤s) (hB : 0<B)
    (a b : Fin n → ℝ) (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i)
    (ga : 2*rms a≤ B*sqrt (2/π)) (gb : 2*rms b≤B*sqrt (2/π))
    (P : Fin n → F) (hP : Orthonormal ℝ P)
    (hm : ∀ x, rms x * sqrt (2/π) ≤ ∫ g, s*‖squareAct (diagBy id x) g‖ ∂μ) :
    ∃ u v : ℝ, matrixValue μ s B a P = u ∧ matrixValue μ s B b P = v ∧
      |u-v| ≤ sqrt (2*π)*rms (fun i => a i-b i) := by
  rw [matrix_eq_value μ hi hr hs hB.le ha P hP, matrix_eq_value μ hi hr hs hB.le hb P hP]
  have cpos : 0 < sqrt (2/π) := sqrt_pos.mpr (div_pos (by norm_num) pi_pos)
  have hc : 2/sqrt (2/π)=sqrt (2*π) := by
    apply (div_eq_iff cpos.ne').mpr
    rw [← Real.sqrt_mul (by positivity : 0≤2*π)]
    have he : 2*π*(2/π)=4 := by field_simp; ring
    rw [he]
    norm_num
  rw [← hc]
  apply variation hn cpos hB ga gb
  · intro x
    exact integral_nonneg fun _ => le_max_right _ _
  · have hzero (g : Input (Fin n)) : squareAct (diagBy id (fun _ : Fin n => (0:ℝ))) g=0 := by
      ext i
      simp [squareAct_diag]
    simp [charge,hzero,hinge]
  · intro x
    let q := ShellMatrix.update (columns (diagBy id x))
    have hq (g) : q g = squareAct (diagBy id x) g := by rw [squareAct_columns]; exact ShellMatrix.update_apply _ _
    have h := Moderate.hinge_mean_bounds ((q.integrable_comp hi).norm.const_mul s)
    simp_rw [hq] at h
    exact (hm _).trans h.2

theorem finite_width_stability {m : ℕ} {B : ℝ} (hB : 0<B)
    (a b : Fin (m+1) → ℝ) (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i)
    (ga : 2*rms a ≤ B*sqrt (2/π)) (gb : 2*rms b ≤ B*sqrt (2/π))
    (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) :
    let stable := fun μ s => ∃ u v : ℝ, matrixValue μ s B a P = u ∧ matrixValue μ s B b P = v ∧
      |u-v| ≤ sqrt (2*π)*rms (fun i => a i-b i)
    stable (ambientSphere (m+1)) 1 ∧ stable (stdGaussian (Space m)) (1/sqrt (m+1:ℕ)) := by
  constructor
  · apply matrix_stability (Nat.succ_pos m) _ ambientSphere_integrable (ambientSphere_invariant _)
      zero_le_one hB a b ha hb ga gb P hP
    intro x
    simpa using (mean_bounds x).2
  · apply matrix_stability (Nat.succ_pos m) _ standard_integrable standard_invariant
      (by positivity) hB a b ha hb ga gb P hP
    intro x
    simpa only [one_div] using (mean_bounds x).1

end
end MuonOutlier.SpectralStability
