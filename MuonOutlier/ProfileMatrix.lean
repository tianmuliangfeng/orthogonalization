import MuonOutlier.MatrixBlockObjectiveReduction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Finite-width matrix reduction for continuous, increasing, convex radial costs. -/
namespace MuonOutlier.ProfileMatrix
open MeasureTheory Set BlockSymmetry WithLp MatrixBlockObjective
open scoped BigOperators
noncomputable section
variable {ι J F : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def square (μ : Measure (Input ι)) (H : ℝ → ℝ) (B : ℝ) (a : ι → ℝ) (A : Square ι) :=
  B*(∫ x, H ‖squareAct A x‖ ∂μ)-∑ i, a i*A i i

def rect (μ : Measure (Input ι)) (H : ℝ → ℝ) (B : ℝ) (a : ι → ℝ) (P Q : ι → F) :=
  B*(∫ x, H ‖act Q x‖ ∂μ)-∑ i, a i*inner ℝ (P i) (Q i)

omit [DecidableEq ι] in
theorem compression_integrable (μ : Measure (Input ι))
    (H : ℝ → ℝ) (hm : Monotone H) (B : ℝ) (hB : 0≤B)
    (a : ι → ℝ) (P Q : ι → F) (hP : Orthonormal ℝ P)
    (hi : Integrable (fun x => H ‖squareAct (compress P Q) x‖) μ)
    (hj : Integrable (fun x => H ‖act Q x‖) μ) :
    square μ H B a (compress P Q) ≤ rect μ H B a P Q := by
  unfold square rect
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ hB
  exact integral_mono hi hj (fun x => hm (compress_norm_le P Q hP x))

omit [DecidableEq ι] in
theorem compression (μ : Measure (Input ι)) (hμ : ∀ f : Input ι → ℝ, Continuous f → Integrable f μ)
    (H : ℝ → ℝ) (hH : Continuous H) (hm : Monotone H) (B : ℝ) (hB : 0≤B)
    (a : ι → ℝ) (P Q : ι → F) (hP : Orthonormal ℝ P) :
    square μ H B a (compress P Q) ≤ rect μ H B a P Q :=
  compression_integrable μ H hm B hB a P Q hP (hμ _ (hH.comp (squareAct_continuous _).norm))
    (hμ _ (hH.comp (act_continuous _).norm))

omit [DecidableEq ι] in
theorem convex_integrable (μ : Measure (Input ι))
    (H : ℝ → ℝ) (hi : ∀ A : Square ι, Integrable (fun x => H ‖squareAct A x‖) μ) (hm : Monotone H) (hc : ConvexOn ℝ univ H)
    (B : ℝ) (hB : 0≤B) (a : ι → ℝ) : ConvexOn ℝ univ (square μ H B a) := by
  refine ⟨convex_univ,?_⟩
  intro A _ C _ u v hu hv huv
  have hact x : squareAct (u • A + v • C) x = u • squareAct A x + v • squareAct C x := by
    ext i
    change ∑ j, (u*A i j + v*C i j)*x j = u*(∑ j,A i j*x j) + v*(∑ j,C i j*x j)
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  have hpoint x : H ‖squareAct (u • A + v • C) x‖ ≤ u*H ‖squareAct A x‖ + v*H ‖squareAct C x‖ := by
    rw [hact]
    apply (hm (norm_add_le _ _)).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv]
    exact hc.2 (mem_univ _) (mem_univ _) hu hv huv
  have h := integral_mono (hi _) (((hi A).const_mul u).add ((hi C).const_mul v)) hpoint
  change (∫ x,H ‖squareAct (u • A + v • C) x‖ ∂μ) ≤ ∫ x,u*H ‖squareAct A x‖ + v*H ‖squareAct C x‖ ∂μ at h
  rw [integral_add ((hi A).const_mul u) ((hi C).const_mul v),integral_const_mul,integral_const_mul] at h
  have hl : (∑ i, a i * ((u • A + v • C) i i)) = u*(∑ i,a i*A i i) + v*(∑ i,a i*C i i) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  simp only [square,smul_eq_mul,hl]
  linarith only [mul_le_mul_of_nonneg_left h hB]
omit [DecidableEq ι] in
theorem convex (μ : Measure (Input ι)) (hμ : ∀ f : Input ι → ℝ, Continuous f → Integrable f μ)
    (H : ℝ → ℝ) (hH : Continuous H) (hm : Monotone H) (hc : ConvexOn ℝ univ H)
    (B : ℝ) (hB : 0≤B) (a : ι → ℝ) : ConvexOn ℝ univ (square μ H B a) :=
  convex_integrable μ H (fun A => hμ _ (hH.comp (squareAct_continuous A).norm)) hm hc B hB a

theorem sign_invariance {μ : Measure (Input ι)} (hrot : Invariant μ)
    (H : ℝ → ℝ) (hH : Continuous H) (B : ℝ) (a : ι → ℝ) (p : ι) (A : Square ι) :
    square μ H B a (signConj p A) = square μ H B a A := by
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
  unfold square
  simp_rw [hact,e.norm_map,hd]
  rw [integrate_rotated hrot e (fun x => H ‖squareAct A x‖) (hH.comp (squareAct_continuous A).norm)]

omit [DecidableEq ι] in
theorem perm {μ : Measure (Input ι)} (hrot : Invariant μ)
    (H : ℝ → ℝ) (hH : Continuous H) (B : ℝ) (tag : ι → J) (a : J → ℝ) (π : Equiv.Perm ι)
    (hπ : ∀ i, tag (π i) = tag i) (A : Square ι) :
    square μ H B (a ∘ tag) (permConj π A) = square μ H B (a ∘ tag) A := by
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
  unfold square
  simp_rw [hact,e.symm.norm_map,hdiag]
  rw [integrate_rotated hrot e (fun x => H ‖squareAct A x‖) (hH.comp (squareAct_continuous A).norm)]

theorem abs_le (μ : Measure (Input ι)) (H : ℝ → ℝ) (B : ℝ) (tag : ι → J)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (d : J → ℝ) :
    square μ H B (a ∘ tag) (diagBy tag fun j => |d j|) ≤
      square μ H B (a ∘ tag) (diagBy tag d) := by
  have hr (x : Input ι) : ‖squareAct (diagBy tag (fun j => |d j|)) x‖ =
      ‖squareAct (diagBy tag d) x‖ := by
    have hq : ‖squareAct (diagBy tag (fun j => |d j|)) x‖^2 = ‖squareAct (diagBy tag d) x‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq,squareAct_diag,mul_pow,sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
  unfold square
  simp_rw [hr]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  simp only [diagBy,ite_true,Function.comp_apply]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (ha _)

theorem aligned (μ : Measure (Input ι)) (H : ℝ → ℝ) (B : ℝ) (a : ι → ℝ)
    (P : ι → F) (hP : Orthonormal ℝ P) (tag : ι → J) (d : J → ℝ) :
    rect μ H B a P (fun i => d (tag i) • P i) = square μ H B a (diagBy tag d) := by
  have hr (x : Input ι) : ‖act (fun i => d (tag i) • P i) x‖ = ‖squareAct (diagBy tag d) x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [frame_norm_sq P hP _ x, EuclideanSpace.real_norm_sq_eq,squareAct_diag,mul_comm]
  simp only [rect,square,hr,real_inner_smul_right,real_inner_self_eq_norm_sq,hP.norm_eq_one,
    one_pow,mul_one,diagBy,ite_true]

theorem competitor_integrable (μ : Measure (Input ι)) [IsProbabilityMeasure μ]
    (hrot : Invariant μ) (H : ℝ → ℝ) (B : ℝ)
    (hs : ∀ A : Square ι, Integrable (fun x => H ‖squareAct A x‖) μ)
    (hr : ∀ Q : ι → F, Integrable (fun x => H ‖act Q x‖) μ)
    (hH : Continuous H) (hm : Monotone H) (hc : ConvexOn ℝ univ H) (hB : 0 ≤ B) (tag : ι → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : ι → F) (hP : Orthonormal ℝ P) (Q : ι → F) :
    ∃ d : J → ℝ, (∀ j, 0 ≤ d j) ∧
      rect μ H B (a ∘ tag) P (fun i => d (tag i) • P i) ≤ rect μ H B (a ∘ tag) P Q := by
  obtain ⟨d,hd⟩ := reduce_to_blocks tag (square μ H B (a ∘ tag))
    (convex_integrable μ H hs hm hc B hB _) (sign_invariance hrot H hH B _)
    (perm hrot H hH B tag a) (compress P Q)
  refine ⟨fun j => |d j|, fun j => abs_nonneg _, ?_⟩
  rw [aligned μ H B (a ∘ tag) P hP tag (fun j => |d j|)]
  exact (abs_le μ H B tag a ha d).trans (hd.trans
    (compression_integrable μ H hm B hB _ P Q hP (hs _) (hr _)))

theorem competitor (μ : Measure (Input ι)) [IsProbabilityMeasure μ]
    (hμ : ∀ f : Input ι → ℝ, Continuous f → Integrable f μ) (hrot : Invariant μ) (H : ℝ → ℝ) (B : ℝ)
    (hH : Continuous H) (hm : Monotone H) (hc : ConvexOn ℝ univ H) (hB : 0 ≤ B) (tag : ι → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : ι → F) (hP : Orthonormal ℝ P) (Q : ι → F) :
    ∃ d : J → ℝ, (∀ j, 0 ≤ d j) ∧
      rect μ H B (a ∘ tag) P (fun i => d (tag i) • P i) ≤ rect μ H B (a ∘ tag) P Q :=
  competitor_integrable μ hrot H B (fun A => hμ _ (hH.comp (squareAct_continuous A).norm))
    (fun Q => hμ _ (hH.comp (act_continuous Q).norm)) hH hm hc hB tag a ha P hP Q

/-- Equality of unrestricted and block suprema, even when the gain can be unbounded. -/
theorem optimized_integrable (μ : Measure (Input ι)) [IsProbabilityMeasure μ]
    (hrot : Invariant μ) (H : ℝ → ℝ) (B : ℝ)
    (hs : ∀ A : Square ι, Integrable (fun x => H ‖squareAct A x‖) μ)
    (hr : ∀ Q : ι → F, Integrable (fun x => H ‖act Q x‖) μ)
    (hH : Continuous H) (hm : Monotone H) (hc : ConvexOn ℝ univ H) (hB : 0 ≤ B) (tag : ι → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : ι → F) (hP : Orthonormal ℝ P) :
    (⨆ Q : ι → F, ((-rect μ H B (a ∘ tag) P Q : ℝ) : EReal)) =
      ⨆ d : {d : J → ℝ // ∀ j, 0 ≤ d j}, ((-square μ H B (a ∘ tag) (diagBy tag d.val) : ℝ) : EReal) := by
  apply le_antisymm <;> apply iSup_le
  · intro Q
    obtain ⟨d,hd,h⟩ := competitor_integrable μ hrot H B hs hr hH hm hc hB tag a ha P hP Q
    rw [aligned μ H B _ P hP tag] at h
    exact le_iSup_of_le (⟨d,hd⟩ : {d : J → ℝ // ∀ j, 0 ≤ d j})
      (EReal.coe_le_coe_iff.mpr (neg_le_neg h))
  · intro d
    apply le_iSup_of_le (fun i => d.val (tag i) • P i)
    rw [aligned μ H B _ P hP tag]

theorem optimized (μ : Measure (Input ι)) [IsProbabilityMeasure μ]
    (hμ : ∀ f : Input ι → ℝ, Continuous f → Integrable f μ) (hrot : Invariant μ) (H : ℝ → ℝ) (B : ℝ)
    (hH : Continuous H) (hm : Monotone H) (hc : ConvexOn ℝ univ H) (hB : 0 ≤ B) (tag : ι → J) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P : ι → F) (hP : Orthonormal ℝ P) :
    (⨆ Q : ι → F, ((-rect μ H B (a ∘ tag) P Q : ℝ) : EReal)) =
      ⨆ d : {d : J → ℝ // ∀ j, 0 ≤ d j}, ((-square μ H B (a ∘ tag) (diagBy tag d.val) : ℝ) : EReal) :=
  optimized_integrable μ hrot H B (fun A => hμ _ (hH.comp (squareAct_continuous A).norm))
    (fun Q => hμ _ (hH.comp (act_continuous Q).norm)) hH hm hc hB tag a ha P hP


end
end MuonOutlier.ProfileMatrix
