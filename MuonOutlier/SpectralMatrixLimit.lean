import MuonOutlier.SpectralMatrixComparison
import MuonOutlier.BinaryOptimum

/-! E.1, E.2 and G.1 for unrestricted matrices in singular coordinates,
including eventual finiteness of extended-real optima and both polar rays. -/
namespace MuonOutlier.SpectralMatrixLimit
open Set Filter Real MeasureTheory ProbabilityTheory SpectralSequence MatrixBlockObjective
open BlockDual GaussianOptimum
open scoped Topology
noncomputable section

variable {J : Type*} [Fintype J] [Nonempty J]
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

def angValue (θ s : J → ℝ) (b : ℝ) : ℝ := sSup (gain s '' {y | Feasible (angularSet θ b) y})

theorem sphere_common_max (D : Data J) (B : Budget) :
    IsGreatest (gain D.mass '' (common ∩ {y | Feasible (angularSet D.theta B.b) y})) 1 := by
  have ht : D.theta ∈ angularSet D.theta B.b := by
    refine ⟨D.theta_pos,sum_theta D,?_⟩
    simpa [angularRate,fun j => (D.theta_pos j).ne'] using B.nonneg
  refine ⟨⟨fun _ => 1, ⟨fun _ _ => rfl, fun _ => zero_le_one, ?_⟩, ?_⟩, ?_⟩
  · intro u hu
    simpa [energy] using hu.2.1.le
  · simpa [gain] using sum_mass D
  · rintro _ ⟨y,⟨hcom,hf⟩,rfl⟩
    let i := Classical.arbitrary J
    have he := hf.2 _ ht
    have hg : gain D.mass y = y i := by
      simp [gain, fun j => hcom j i, ← Finset.sum_mul,sum_mass D]
    have hsq : (y i)^2 ≤ 1 := by
      simpa [energy,fun j => hcom j i,← Finset.sum_mul,sum_theta D] using he
    rw [hg]
    nlinarith [sq_nonneg (y i-1)]

structure AngularLimit (D : Data J) (B : Budget) (u : J → ℝ) : Prop where
  member : u ∈ angularSet D.theta B.b
  dual : IsLeast ((fun z => sqrt (dualSq D.mass z)) '' angularSet D.theta B.b) (sqrt (dualSq D.mass u))
  value : angValue D.theta D.mass B.b = sqrt (dualSq D.mass u)
  feasible : Feasible (angularSet D.theta B.b) (fun j => D.mass j/(u j*sqrt (dualSq D.mass u)))
  gain_eq : gain D.mass (fun j => D.mass j/(u j*sqrt (dualSq D.mass u))) = sqrt (dualSq D.mass u)
  primal : IsGreatest (gain D.mass '' {y | Feasible (angularSet D.theta B.b) y}) (sqrt (dualSq D.mass u))
  dual_unique : ∀ w ∈ angularSet D.theta B.b,
    IsMinOn (fun z => sqrt (dualSq D.mass z)) (angularSet D.theta B.b) w → w = u
  scales_unique : ∀ y, Feasible (angularSet D.theta B.b) y → gain D.mass y = sqrt (dualSq D.mass u) →
    y = fun j => D.mass j/(u j*sqrt (dualSq D.mass u))
  zero_budget : B.b = 0 → u = D.theta
  threshold : angValue D.theta D.mass B.b = 1 ↔ angularRate D.theta D.mass ≤ B.b

/-- E.1. The free supremum is over every rectangular update and the polar
supremum over all nonnegative step sizes. -/
theorem sphere_matrix_limit (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    FiniteLimit (fun n => free (ambientSphere n) 1 (B.slope n) (D.layout n) (P n))
      (angValue D.theta D.mass B.b) ∧
    FiniteLimit (fun n => polar (ambientSphere n) 1 (B.slope n) (D.layout n) (P n)) 1 ∧
    ∃ u, AngularLimit D B u := by
  obtain ⟨u,hu,hd,hf,hg,hm,hu',hy,hzero,hthr,hlim,_⟩ :=
    AngularOptimum.angular_block_gain_and_scales (sphere D B)
  have hv : angValue D.theta D.mass B.b = sqrt (dualSq D.mass u) := hm.csSup_eq
  have he := eventual_sphere_values D B P hP
  refine ⟨finiteLimit_of_eventual_coe (he.mono fun _ h => h.1) (hv.symm ▸ hlim), ?_,
    u, ⟨hu,hd,hv,hf,hg,hm,hu',hy,hzero,hv.symm ▸ hthr⟩⟩
  apply finiteLimit_of_eventual_coe (he.mono fun _ h => h.2)
  apply AngularOptimum.optimum_converges (sphere D B) common_closed
    (fun _ _ => rfl) _ (sphere_common_max D B)
  intro x hx a _ i j
  exact congrArg (a * ·) (hx i j)

def aligned {J Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : ℕ}
    (μ : Measure (Input (Fin n))) (scale B : ℝ) (L : Layout J n)
    (P : Fin n → Y) (d : J → ℝ) : ℝ :=
  -rectLoss μ scale B (L.level ∘ tag L) P (fun i => d (tag L i) • P i)

/-- G.1. The exact KKT characterization, strictness/flat cases and radial
equation are in GaussianPhase.Limit. The final clause uses physical matrix
scores for the near-optimal block updates. -/
theorem gaussian_matrix_limit (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∃ h u, GaussianPhase.Limit (gauss D B) h u ∧
      FiniteLimit (fun n => free (stdGaussian (Input (Fin n))) (1/sqrt n) (B.slope n) (D.layout n) (P n))
        (sqrt (dualSq D.mass u)) ∧
      FiniteLimit (fun n => polar (stdGaussian (Input (Fin n))) (1/sqrt n) (B.slope n) (D.layout n) (P n))
        (sqrt (1/h)) ∧
      ∀ x : ℕ → J → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
        (∀ᶠ n in atTop, ∀ j, 0 ≤ x n j) →
        (∀ᶠ n in atTop, (free (stdGaussian (Input (Fin n))) (1/sqrt n) (B.slope n)
          (D.layout n) (P n)).toReal - err n ≤ aligned (stdGaussian (Input (Fin n))) (1/sqrt n)
            (B.slope n) (D.layout n) (P n) (x n)) →
        Tendsto x atTop (𝓝 (fun j => D.mass j/(u j*sqrt (dualSq D.mass u)))) := by
  obtain ⟨h,u,H⟩ := GaussianPhase.gaussian_block_phase (gauss D B) (sum_theta D)
  have he := eventual_gaussian_values D B P hP
  refine ⟨h,u,H,finiteLimit_of_eventual_coe (he.mono fun _ h => h.1) H.free_limit,
    finiteLimit_of_eventual_coe (he.mono fun _ h => h.2) H.polar_limit,?_⟩
  intro x err herr hnn hnear
  apply H.free_scales x err herr hnn
  filter_upwards [he,hnear,eventual_nonempty D,B.growth.eventually_ge_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hn hclose hsize hb hpos
  cases n with
  | zero => omega
  | succ m =>
    rw [hn.1, EReal.toReal_coe] at hclose
    unfold aligned at hclose
    rw [rectLoss_block _ _ _ _ _ (hP _) (tag (D.layout (m+1))) (x (m+1))] at hclose
    rw [gaussian_score D B (x (m+1)) hsize hb] at hclose
    exact hclose

end
end MuonOutlier.SpectralMatrixLimit
