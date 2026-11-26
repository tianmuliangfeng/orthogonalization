import MuonOutlier.SpectralMatrixCorollaries
/-! A polar ray only sees the nuclear norm in the linear term. This
transfers the fixed-block limits to arbitrary normalized varying spectra. -/
namespace MuonOutlier.ContinuumPolar
open Filter Set MeasureTheory ProbabilityTheory Real SpectralSequence SpectralMatrixLimit MatrixBlockObjective
open scoped Topology BigOperators
noncomputable section
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

def ray {n : ℕ} (μ : Measure (Input (Fin n))) (scale B : ℝ) (a : Fin n → ℝ) (P : Fin n → F n) : EReal :=
  ⨆ t : Ici (0:ℝ), ((-rectLoss μ scale B (fun i => a i/n) P (fun i => (t:ℝ) • P i) : ℝ):EReal)

theorem ray_eq_block {J : Type*} [Fintype J] {n : ℕ}
    (μ : Measure (Input (Fin n))) (scale B : ℝ) (a : Fin n → ℝ)
    (P : Fin n → F n) (hP : Orthonormal ℝ P) (L : Layout J n)
    (hs : ∑ i, a i/n = ∑ j, share L j) :
    ray μ scale B a P = polar μ scale B L P := by
  have hsum : ∑ i, (L.level ∘ tag L) i = ∑ j,share L j := by
    rw [← L.index.sum_comp (fun i => (L.level ∘ tag L) i),Fintype.sum_sigma]
    simp [tag,nsmul_eq_mul,share]
  unfold ray polar
  congr 1
  funext t
  simp only [rectLoss,real_inner_smul_right,real_inner_self_eq_norm_sq,hP.norm_eq_one,one_pow,mul_one,
    ← Finset.sum_mul,hs,hsum]

theorem width_ray_limits {J : Type*} [Fintype J] [Nonempty J] (D : Data J) (B : Budget)
    (a : ∀ n, Fin n → ℝ) (hnorm : ∀ᶠ n in atTop, ∑ i, a n i/n=1)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    FiniteLimit (fun n => ray (ambientSphere n) 1 (B.slope n) (a n) (P n)) 1 ∧
    FiniteLimit (fun n => ray (stdGaussian (Input (Fin n))) (1/sqrt n) (B.slope n) (a n) (P n))
      (LargeBudget.polar B.b) := by
  have hS := (sphere_matrix_limit D B P hP).2.1
  have hG := ((matrix_large_budget_gap D P hP).1 B).2
  have htransfer (μ : ∀ n, Measure (Input (Fin n))) (s : ℕ → ℝ) (c : ℝ)
      (h : FiniteLimit (fun n => polar (μ n) (s n) (B.slope n) (D.layout n) (P n)) c) :
      FiniteLimit (fun n => ray (μ n) (s n) (B.slope n) (a n) (P n)) c := by
    have he : ∀ᶠ n in atTop, ray (μ n) (s n) (B.slope n) (a n) (P n) =
        polar (μ n) (s n) (B.slope n) (D.layout n) (P n) := by
      filter_upwards [hnorm,D.norm_one] with n hn hd
      exact ray_eq_block _ _ _ _ _ (hP _) _ (hn.trans hd.symm)
    refine ⟨?_,h.2.congr' (he.mono fun _ hh => congrArg EReal.toReal hh.symm)⟩
    filter_upwards [he,h.1] with n hn hf
    simpa only [hn] using hf
  exact ⟨htransfer _ _ _ hS,htransfer _ _ _ hG⟩
end
end MuonOutlier.ContinuumPolar
