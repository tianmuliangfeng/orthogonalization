import MuonOutlier.MatrixBlockObjective
import MuonOutlier.BlockSymmetry
import Mathlib.Data.EReal.Basic

/-! Exact finite-dimensional reduction of the unrestricted matrix loss. -/
namespace MuonOutlier.MatrixBlockObjective
open MeasureTheory Set BlockSymmetry WithLp ProbabilityTheory
open scoped BigOperators
noncomputable section

variable {ι J F : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem squareLoss_sign {μ : Measure (Input ι)} (hrot : Invariant μ)
    (scale B : ℝ) (a : ι → ℝ) (p : ι) (A : Square ι) :
    squareLoss μ scale B a (signConj p A) = squareLoss μ scale B a A := by
  let flip := fun i : ι => if i=p then LinearIsometryEquiv.neg ℝ (E := ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ
  let e := LinearIsometryEquiv.piLpCongrRight 2 flip
  have he (x : Input ι) (i : ι) : (e x) i = sign p i*x i := by
    change flip i (x i) = _
    by_cases h : i=p <;> simp [flip,sign,h]
  have hact (x : Input ι) : squareAct (signConj p A) x = e (squareAct A (e x)) := by
    ext i
    rw [he]
    change ∑ j, (sign p i*sign p j*A i j)*x j = sign p i*(∑ j,A i j*(e x) j)
    simp only [he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hd (i : ι) : signConj p A i i = A i i := by
    by_cases h : i=p <;> simp [signConj,sign,h]
  unfold squareLoss
  simp_rw [hact,e.norm_map,hd]
  rw [integrate_rotated hrot e (fun x => hinge scale ‖squareAct A x‖) (by unfold hinge; fun_prop)]

omit [DecidableEq ι] in
theorem squareLoss_perm {μ : Measure (Input ι)} (hrot : Invariant μ)
    (scale B : ℝ) (tag : ι → J) (a : J → ℝ) (π : Equiv.Perm ι)
    (hπ : ∀ i, tag (π i) = tag i) (A : Square ι) :
    squareLoss μ scale B (a ∘ tag) (permConj π A) = squareLoss μ scale B (a ∘ tag) A := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
  have hact (x : Input ι) : squareAct (permConj π A) x = e.symm (squareAct A (e x)) := by
    ext i
    have hi (y : Input ι) : (e.symm y) i = y (π i) := by
      unfold e
      rw [LinearIsometryEquiv.piLpCongrLeft_symm]
      rfl
    rw [hi]
    change (∑ j,A (π i) (π j)*x j) = ∑ j,A (π i) j*x (π.symm j)
    simpa using Equiv.sum_comp π (fun j => A (π i) j*x (π.symm j))
  have hdiag : (∑ i, (a ∘ tag) i * permConj π A i i) = ∑ i, (a ∘ tag) i * A i i := by
    simpa [Function.comp_def,permConj,hπ] using Equiv.sum_comp π (fun i => a (tag i)*A i i)
  unfold squareLoss
  simp_rw [hact,e.symm.norm_map,hdiag]
  rw [integrate_rotated hrot e (fun x => hinge scale ‖squareAct A x‖) (by unfold hinge; fun_prop)]

theorem squareAct_diag (tag : ι → J) (d : J → ℝ) (x : Input ι) (i : ι) :
    squareAct (diagBy tag d) x i = d (tag i)*x i := by
  simp [squareAct,diagBy,ite_mul]

theorem diag_loss_abs_le (μ : Measure (Input ι)) (scale B : ℝ) (tag : ι → J)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (d : J → ℝ) :
    squareLoss μ scale B (a ∘ tag) (diagBy tag fun j => |d j|) ≤
      squareLoss μ scale B (a ∘ tag) (diagBy tag d) := by
  have hr (x : Input ι) : ‖squareAct (diagBy tag (fun j => |d j|)) x‖ =
      ‖squareAct (diagBy tag d) x‖ := by
    have hq : ‖squareAct (diagBy tag (fun j => |d j|)) x‖^2 = ‖squareAct (diagBy tag d) x‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq,squareAct_diag,mul_pow,sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
  unfold squareLoss
  simp_rw [hr]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  simp only [diagBy,ite_true,Function.comp_apply]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (ha _)

theorem rectLoss_block (μ : Measure (Input ι)) (scale B : ℝ) (a : ι → ℝ)
    (P : ι → F) (hP : Orthonormal ℝ P) (tag : ι → J) (d : J → ℝ) :
    rectLoss μ scale B a P (fun i => d (tag i) • P i) = squareLoss μ scale B a (diagBy tag d) := by
  have hr (x : Input ι) : ‖act (fun i => d (tag i) • P i) x‖ = ‖squareAct (diagBy tag d) x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [frame_norm_sq P hP _ x, EuclideanSpace.real_norm_sq_eq,squareAct_diag,mul_comm]
  simp only [rectLoss,squareLoss,hr,real_inner_smul_right,real_inner_self_eq_norm_sq,hP.norm_eq_one,
    one_pow,mul_one,diagBy,ite_true]

/-- Every rectangular update admits a nonnegative block-aligned competitor. -/
theorem block_competitor (μ : Measure (Input ι)) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hrot : Invariant μ) (scale B : ℝ)
    (hs : 0 ≤ scale) (hB : 0 ≤ B) (tag : ι → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : ι → F) (hP : Orthonormal ℝ P) (Q : ι → F) :
    ∃ d : J → ℝ, (∀ j, 0 ≤ d j) ∧
      rectLoss μ scale B (a ∘ tag) P (fun i => d (tag i) • P i) ≤ rectLoss μ scale B (a ∘ tag) P Q := by
  obtain ⟨d,hd⟩ := reduce_to_blocks tag (squareLoss μ scale B (a ∘ tag))
    (squareLoss_convex μ hμ scale B hs hB _) (squareLoss_sign hrot _ _ _)
    (squareLoss_perm hrot scale B tag a) (compress P Q)
  refine ⟨fun j => |d j|, fun j => abs_nonneg _, ?_⟩
  rw [rectLoss_block μ scale B (a ∘ tag) P hP tag (fun j => |d j|)]
  exact (diag_loss_abs_le μ scale B tag a ha d).trans (hd.trans
    (compression_loss_le μ hμ scale B hs hB _ P Q hP))

/-- Equality of unrestricted and block suprema, even when the gain can be unbounded. -/
theorem optimized_gain_eq_block (μ : Measure (Input ι)) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hrot : Invariant μ) (scale B : ℝ)
    (hs : 0 ≤ scale) (hB : 0 ≤ B) (tag : ι → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : ι → F) (hP : Orthonormal ℝ P) :
    (⨆ Q : ι → F, ((-rectLoss μ scale B (a ∘ tag) P Q : ℝ) : EReal)) =
      ⨆ d : {d : J → ℝ // ∀ j, 0 ≤ d j}, ((-squareLoss μ scale B (a ∘ tag) (diagBy tag d.val) : ℝ) : EReal) := by
  apply le_antisymm <;> apply iSup_le
  · intro Q
    obtain ⟨d,hd,h⟩ := block_competitor μ hμ hrot scale B hs hB tag a ha P hP Q
    rw [rectLoss_block μ scale B _ P hP tag] at h
    exact le_iSup_of_le (⟨d,hd⟩ : {d : J → ℝ // ∀ j, 0 ≤ d j})
      (EReal.coe_le_coe_iff.mpr (neg_le_neg h))
  · intro d
    apply le_iSup_of_le (fun i => d.val (tag i) • P i)
    rw [rectLoss_block μ scale B _ P hP tag]


/-- Finite-width boundedness is equivalent in the rectangular and reduced problems. -/
theorem bounded_gains_iff (μ : Measure (Input ι)) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hrot : Invariant μ) (scale B : ℝ)
    (hs : 0 ≤ scale) (hB : 0 ≤ B) (tag : ι → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : ι → F) (hP : Orthonormal ℝ P) :
    BddAbove (Set.range (fun Q : ι → F => -rectLoss μ scale B (a ∘ tag) P Q)) ↔
      BddAbove (Set.range (fun d : {d : J → ℝ // ∀ j, 0 ≤ d j} =>
        -squareLoss μ scale B (a ∘ tag) (diagBy tag d.val))) := by
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨d,rfl⟩
    change -squareLoss μ scale B (a ∘ tag) (diagBy tag d.val) ≤ M
    rw [← rectLoss_block μ scale B (a ∘ tag) P hP tag d.val]
    apply hM
    exact Set.mem_range_self _
  · rintro ⟨M,hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨Q,rfl⟩
    obtain ⟨d,hd,h⟩ := block_competitor μ hμ hrot scale B hs hB tag a ha P hP Q
    rw [rectLoss_block μ scale B (a ∘ tag) P hP tag d] at h
    apply (neg_le_neg h).trans
    exact hM (Set.mem_range_self (⟨d,hd⟩ : {d : J → ℝ // ∀ j, 0 ≤ d j}))

/-- E.1's actual ambient sphere law and unit input scaling. -/
theorem sphere_matrix_value {n : ℕ} [NeZero n] (B : ℝ) (hB : 0 ≤ B)
    (tag : Fin n → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : Fin n → F) (hP : Orthonormal ℝ P) :
    (⨆ Q : Fin n → F, ((-rectLoss (ambientSphere n) 1 B (a ∘ tag) P Q : ℝ) : EReal)) =
      ⨆ d : {d : J → ℝ // ∀ j, 0 ≤ d j}, ((-squareLoss (ambientSphere n) 1 B (a ∘ tag)
        (diagBy tag d.val) : ℝ) : EReal) :=
  optimized_gain_eq_block _ ambientSphere_integrable (ambientSphere_invariant n) 1 B
    zero_le_one hB tag a ha P hP

/-- G.1's actual Gaussian with covariance I/n, represented by scaling
a sample from the standard Gaussian by 1/√n in the hinge. -/
theorem gaussian_matrix_value {n : ℕ} [NeZero n] (B : ℝ) (hB : 0 ≤ B)
    (tag : Fin n → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : Fin n → F) (hP : Orthonormal ℝ P) :
    let μ := stdGaussian (Input (Fin n))
    let s := 1/Real.sqrt n
    (⨆ Q : Fin n → F, ((-rectLoss μ s B (a ∘ tag) P Q : ℝ) : EReal)) =
      ⨆ d : {d : J → ℝ // ∀ j, 0 ≤ d j}, ((-squareLoss μ s B (a ∘ tag)
        (diagBy tag d.val) : ℝ) : EReal) :=
  optimized_gain_eq_block _ standard_integrable standard_invariant _ B (by positivity)
    hB tag a ha P hP

end
end MuonOutlier.MatrixBlockObjective

