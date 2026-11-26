import MuonOutlier.PowerGaussianScores

/-! The Gaussian power-hinge extension following Theorem G.1, including the
physical unrestricted and polar gains and both near-optimal scale limits. -/
namespace MuonOutlier.PowerGaussian
open Set Filter Real MeasureTheory ProbabilityTheory SpectralSequence MatrixBlockObjective
open BlockDual BlockSymmetry SpectralMatrixLimit GaussianOptimum
open scoped Topology
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J]
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

def alignedGain {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : ℕ}
    (p B : ℝ) (L : Layout J n) (P : Fin n → Y) (d : J → ℝ) : ℝ :=
  -ProfileMatrix.rect (stdGaussian (Input (Fin n))) (cost p (1/sqrt n)) B (L.level ∘ tag L) P
    (fun i => d (tag L i) • P i)

omit [Nonempty J] in
theorem eventual_scores {p : ℝ} (hp : 1≤p) (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∀ᶠ n in atTop, ∀ d, alignedGain p (B.slope n) (D.layout n) (P n) d =
      score (regime D B p hp).p (regime D B p hp).q (regime D B p hp).sN (regime D B p hp).B n d := by
  filter_upwards [eventual_nonempty D,B.growth.eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ)]
    with n hsize hb hpos
  cases n with
  | zero => omega
  | succ m =>
    intro d
    unfold alignedGain
    rw [ProfileMatrix.aligned _ _ _ _ _ (hP _) (tag (D.layout (m+1))) d]
    exact physical_score hp D B d hsize hb

theorem matrix_limit {p : ℝ} (hp : 1≤p) (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∃ h u, GaussianPhase.Limit (regime D B p hp) h u ∧
      FiniteLimit (fun n => freeValue p (B.slope n) (D.layout n) (P n)) (sqrt (dualSq D.mass u)) ∧
      FiniteLimit (fun n => polarValue p (B.slope n) (D.layout n) (P n)) (sqrt (1/h)) ∧
      (∀ x : ℕ → J → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
        (∀ᶠ n in atTop, ∀ j, 0 ≤ x n j) →
        (∀ᶠ n in atTop, (freeValue p (B.slope n) (D.layout n) (P n)).toReal - err n ≤
          alignedGain p (B.slope n) (D.layout n) (P n) (x n)) →
        Tendsto x atTop (𝓝 (fun j => D.mass j/(u j*sqrt (dualSq D.mass u))))) ∧
      (∀ x : ℕ → J → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
        (∀ᶠ n in atTop, x n ∈ allowed common) →
        (∀ᶠ n in atTop, (polarValue p (B.slope n) (D.layout n) (P n)).toReal - err n ≤
          alignedGain p (B.slope n) (D.layout n) (P n) (x n)) →
        Tendsto x atTop (𝓝 (fun _ => sqrt (1/h)))) := by
  obtain ⟨h,u,H⟩ := GaussianPhase.gaussian_block_phase (regime D B p hp) (sum_theta D)
  have he := eventual_values hp D B P hP
  have hs := eventual_scores hp D B P hP
  refine ⟨h,u,H,finiteLimit_of_eventual_coe (he.mono fun _ hz => hz.1) H.free_limit,
    finiteLimit_of_eventual_coe (he.mono fun _ hz => hz.2) H.polar_limit,?_,?_⟩
  · intro x err herr hnn hnear
    apply H.free_scales x err herr hnn
    filter_upwards [he,hs,hnear] with n hn hsc hclose
    simpa only [hn.1,EReal.toReal_coe,hsc] using hclose
  · intro x err herr hnn hnear
    apply H.polar_scales x err herr hnn
    filter_upwards [he,hs,hnear] with n hn hsc hclose
    simpa only [hn.2,EReal.toReal_coe,hsc] using hclose

end
end MuonOutlier.PowerGaussian
