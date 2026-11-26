import MuonOutlier.DirectionalLaws
import MuonOutlier.DirectionalBlockValues

/-! Limits of the actual rectangular matrix and polar-ray suprema for the sphere
and the normalized Gaussian with orientation-dependent block curvature. -/
namespace MuonOutlier.DirectionalPhysical
open Set Filter MeasureTheory ProbabilityTheory BlockDual DirectionalBlock DirectionalLaws
  MatrixBlockObjective SpectralSequence SpectralMatrixLimit ShellMatrix MatchedMatrix BlockSymmetry
open scoped Topology BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

def domain (J : Type*) (ray : Bool) : Set (J → ℝ) := if ray then GaussianOptimum.common else univ

theorem domain_scales (ray : Bool) : ScaleClass (domain J ray) := by
  cases ray
  · exact scaleClass_univ
  · exact scaleClass_common

def coefficients (D : Data J) (wN : ℕ → J → ℝ) (n : ℕ) (j : J) :=
  2 * wN n j * fraction (D.layout n) j

theorem corrected_value {n : ℕ} [NeZero n] {μ : Measure (Input (Fin n))} [IsProbabilityMeasure μ]
    (hrot : Invariant μ) (hm : ∀ i, (∫ x : Input (Fin n), (x i)^2 ∂μ) = (n:ℝ)⁻¹)
    (D : Data J) (B : Budget) (hB : 0≤B.slope n) (P : Fin n → F n) (hP : Orthonormal ℝ P)
    (wN : ℕ → J → ℝ) (hw : ∀ j, 0≤wN n j) (ray : Bool)
    (score : ℕ → (J → ℝ) → ℝ)
    (hs : ∀ d, -squareLoss μ 1 (B.slope n) ((D.layout n).level ∘ tag (D.layout n))
          (diagBy (tag (D.layout n)) d) = score n d)
    (hb : BddAbove (score n '' GaussianOptimum.allowed (domain J ray))) :
    value μ (B.slope n) (D.layout n) P (wN n) ray =
      (blockValue score (coefficients D wN) (domain J ray) n : ℝ) := by
  have hcost (d : J → ℝ) : coeff (D.layout n) (wN n) d = charge (coefficients D wN n) d := by
    unfold coeff charge coefficients
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [finite_values hrot hm hB _ _ hP _ hw ray]
  simp_rw [hs,hcost]
  obtain ⟨u,hu⟩ := hb
  apply block_sup (f:=fun x => score n x - charge (coefficients D wN n) x) (domain_scales (J:=J) ray).2.1
  refine ⟨u,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  have hc : 0≤ charge (coefficients D wN n) d := Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hw j))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (sq_nonneg _)) (by norm_num)
  exact (sub_le_self _ hc).trans (hu (mem_image_of_mem _ hd))

theorem sphere_limit (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n))
    (wN : ℕ → J → ℝ) (w : J → ℝ) (hw : ∀ j, Tendsto (fun n => wN n j) atTop (𝓝 (w j)))
    (hn : ∀ᶠ n in atTop, ∀ j, 0 ≤ wN n j) (ray : Bool) :
    FiniteLimit (fun n => value (ambientSphere n) (B.slope n) (D.layout n) (P n) (wN n) ray)
      (limitValue D.mass (fun j => 2*w j*D.theta j) (angularSet D.theta B.b) (domain J ray)) := by
  apply finiteLimit_of_eventual_coe (f:=blockValue
    (AngularOptimum.score (sphere D B).p (sphere D B).q (sphere D B).sN (sphere D B).B)
    (coefficients D wN) (domain J ray))
  · filter_upwards [eventually_gt_atTop (0:ℕ), eventual_nonempty D,B.growth.eventually_ge_atTop 0,hn,
      AngularOptimum.eventual_bddAbove (sphere D B) (domain J ray)] with n hn hs hb hwN hbd
    cases n with
    | zero => omega
    | succ m =>
      exact corrected_value (ambientSphere_invariant _) sphere_moment D B hb _ (hP _) wN hwN ray _
        (fun d => sphere_score D B d hs hb) hbd
  · apply sphere_value D B _ _ (domain_scales ray)
    · intro j
      exact (tendsto_const_nhds.mul (hw j)).mul (D.fractions j)
    · filter_upwards [hn] with n hh j
      exact mul_nonneg (mul_nonneg (by norm_num) (hh j)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem gaussian_limit (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n))
    (wN : ℕ → J → ℝ) (w : J → ℝ) (hw : ∀ j, Tendsto (fun n => wN n j) atTop (𝓝 (w j)))
    (hn : ∀ᶠ n in atTop, ∀ j, 0 ≤ wN n j) (ray : Bool) :
    FiniteLimit (fun n => value (shellLaw (gaussianCoupling n)) (B.slope n) (D.layout n) (P n) (wN n) ray)
      (limitValue D.mass (fun j => 2*w j*D.theta j) (gaussianSet D.theta B.b) (domain J ray)) := by
  apply finiteLimit_of_eventual_coe (f:=blockValue
    (GaussianOptimum.score (gauss D B).p (gauss D B).q (gauss D B).sN (gauss D B).B)
    (coefficients D wN) (domain J ray))
  · filter_upwards [eventually_gt_atTop (0:ℕ),eventual_nonempty D,B.growth.eventually_ge_atTop 0,hn,
      GaussianOptimum.eventual_bddAbove (gauss D B) (domain J ray)] with n hn hs hb hwN hbd
    cases n with
    | zero => omega
    | succ m =>
      let _ : IsProbabilityMeasure (gaussianRadialLaw (m+1)) :=
        (Measure.isProbabilityMeasure_map_iff (show Measurable (@normalRadius (m+1)) by unfold normalRadius; fun_prop).aemeasurable).mpr inferInstance
      let _ : IsProbabilityMeasure (shellLaw (gaussianCoupling (m+1))) :=
        (Measure.isProbabilityMeasure_map_iff (show Measurable (fun w : Pair (m+1) => w.1 • w.2.val) by fun_prop).aemeasurable).mpr
          (inferInstanceAs (IsProbabilityMeasure ((gaussianRadialLaw (m+1)).prod (SphereGain.uniformSphere (m+1)))))
      apply corrected_value (μ:=shellLaw (gaussianCoupling (m+1))) (product_invariant (gaussianRadialLaw (m+1)))
        (product_moment _ (radial_second (m+1) (by omega))) D B hb
        _ (hP _) wN hwN ray _ _ hbd
      intro d
      let L := D.layout (m+1)
      have he := gaussian_coupling_loss m (B.slope (m+1)) L (P _) (fun i => d (tag L i) • P _ i)
      rw [rectLoss_block _ _ _ _ _ (hP _) (tag L) d,rectLoss_block _ _ _ _ _ (hP _) (tag L) d] at he
      exact (congrArg Neg.neg he).trans (gaussian_score D B d hs hb)
  · apply gaussian_value D B _ _ (domain_scales ray)
    · intro j
      exact (tendsto_const_nhds.mul (hw j)).mul (D.fractions j)
    · filter_upwards [hn] with n hh j
      exact mul_nonneg (mul_nonneg (by norm_num) (hh j)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end
end MuonOutlier.DirectionalPhysical
