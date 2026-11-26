import MuonOutlier.SpectralMatrixScores

namespace MuonOutlier.SpectralMatrixLimit
open Set Filter MeasureTheory ProbabilityTheory SpectralSequence MatrixBlockObjective
open BlockSymmetry BlockDual GaussianOptimum
open scoped Topology
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J]
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

omit [Fintype J] [Nonempty J] in
theorem block_sup {f : (J → ℝ) → ℝ} {D : Set (J → ℝ)} (h0 : (fun _ => 0) ∈ D)
    (hb : BddAbove (f '' allowed D)) :
    (⨆ x : allowed D, ((f x : ℝ) : EReal)) = (sSup (f '' allowed D) : ℝ) :=
  coe_supremum (allowed D) ⟨(fun _ => 0),h0,fun _ => le_rfl⟩ f hb

omit [Fintype J] in
theorem constant_sup (f : (J → ℝ) → ℝ) :
    (⨆ t : Ici (0:ℝ), ((f (fun _ => t.val) : ℝ):EReal)) =
      ⨆ x : allowed (ι:=J) common, ((f x.val : ℝ):EReal) := by
  apply le_antisymm <;> apply iSup_le
  · intro t
    exact le_iSup (fun x : allowed (ι:=J) common => ((f x.val : ℝ):EReal))
      ⟨fun _ => t.val, ⟨fun _ _ => rfl, fun _ => t.property⟩⟩
  · intro x
    let j := Classical.arbitrary J
    let t : Ici (0:ℝ) := ⟨x.val j,x.property.2 j⟩
    have he : (fun _ : J => t.val) = x.val := funext (fun i => x.property.1 j i)
    exact le_iSup_of_le t (by rw [he])

omit [Fintype J] [Nonempty J] in
theorem free_block_sup (f : (J → ℝ) → ℝ) :
    (⨆ x : {x : J → ℝ // ∀ j, 0 ≤ x j}, ((f x : ℝ):EReal)) =
      ⨆ x : allowed (ι:=J) univ, ((f x.val : ℝ):EReal) := by
  apply le_antisymm <;> apply iSup_le
  · intro x
    exact le_iSup (fun y : allowed (ι:=J) univ => ((f y.val : ℝ):EReal)) ⟨x.val,mem_univ _,x.property⟩
  · intro x
    exact le_iSup (fun y : {z : J → ℝ // ∀ j, 0 ≤ z j} => ((f y.val : ℝ):EReal)) ⟨x.val,x.property.2⟩

theorem eventual_sphere_values (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∀ᶠ n in atTop,
      free (ambientSphere n) 1 (B.slope n) (D.layout n) (P n) =
        (AngularOptimum.optimum (sphere D B) univ n : ℝ) ∧
      polar (ambientSphere n) 1 (B.slope n) (D.layout n) (P n) =
        (AngularOptimum.optimum (sphere D B) common n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), eventual_nonempty D, B.growth.eventually_ge_atTop 0,
    AngularOptimum.eventual_bddAbove (sphere D B) univ,
    AngularOptimum.eventual_bddAbove (sphere D B) common] with n hn hsize hb hfu hpo
  cases n with
  | zero => omega
  | succ m =>
    let L := D.layout (m+1)
    let f := AngularOptimum.score (sphere D B).p (sphere D B).q (sphere D B).sN (sphere D B).B (m+1)
    have hf (d : J → ℝ) : -squareLoss (ambientSphere (m+1)) 1 (B.slope (m+1))
        (L.level ∘ tag L) (diagBy (tag L) d) = f d := sphere_score D B d hsize hb
    constructor
    · rw [free, sphere_matrix_value _ hb _ _ L.level_nonneg _ (hP _)]
      change (⨆ x : {x : J → ℝ // ∀ j, 0 ≤ x j}, ((-squareLoss _ _ _ (L.level ∘ tag L)
        (diagBy (tag L) x.val) : ℝ):EReal)) = _
      simp_rw [hf]
      exact (free_block_sup f).trans (block_sup (mem_univ _) hfu)
    · have hr (t : Ici (0:ℝ)) : -rectLoss (ambientSphere (m+1)) 1 (B.slope (m+1))
          (L.level ∘ tag L) (P (m+1)) (fun i => t.val • P (m+1) i) = f (fun _ => t.val) := by
        rw [show (fun i => t.val • P (m+1) i) =
          (fun i => (fun _ : J => t.val) (tag L i) • P (m+1) i) from rfl,
          rectLoss_block _ _ _ _ _ (hP _) (tag L) (fun _ => t.val)]
        exact hf _
      unfold polar
      change (⨆ t : Ici (0:ℝ), ((-rectLoss _ _ _ (L.level ∘ tag L) _ (fun i => t.val • P (m+1) i) : ℝ):EReal)) = _
      simp_rw [hr]
      exact (constant_sup f).trans (block_sup (fun _ _ => rfl) hpo)

theorem eventual_gaussian_values (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∀ᶠ n in atTop,
      free (stdGaussian (Input (Fin n))) (1/Real.sqrt n) (B.slope n) (D.layout n) (P n) =
        (optimum (gauss D B) univ n : ℝ) ∧
      polar (stdGaussian (Input (Fin n))) (1/Real.sqrt n) (B.slope n) (D.layout n) (P n) =
        (optimum (gauss D B) common n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), eventual_nonempty D, B.growth.eventually_ge_atTop 0,
    eventual_bddAbove (gauss D B) univ, eventual_bddAbove (gauss D B) common] with n hn hsize hb hfu hpo
  cases n with
  | zero => omega
  | succ m =>
    let L := D.layout (m+1)
    let μ := stdGaussian (Input (Fin (m+1)))
    let r := 1/Real.sqrt ((m+1:ℕ):ℝ)
    let f := score (gauss D B).p (gauss D B).q (gauss D B).sN (gauss D B).B (m+1)
    have hf (d : J → ℝ) : -squareLoss μ r (B.slope (m+1))
        (L.level ∘ tag L) (diagBy (tag L) d) = f d := gaussian_score D B d hsize hb
    constructor
    · rw [free, gaussian_matrix_value _ hb _ _ L.level_nonneg _ (hP _)]
      change (⨆ x : {x : J → ℝ // ∀ j, 0 ≤ x j}, ((-squareLoss μ r _ (L.level ∘ tag L)
        (diagBy (tag L) x.val) : ℝ):EReal)) = _
      simp_rw [hf]
      exact (free_block_sup f).trans (block_sup (mem_univ _) hfu)
    · have hr (t : Ici (0:ℝ)) : -rectLoss μ r (B.slope (m+1))
          (L.level ∘ tag L) (P (m+1)) (fun i => t.val • P (m+1) i) = f (fun _ => t.val) := by
        rw [show (fun i => t.val • P (m+1) i) =
          (fun i => (fun _ : J => t.val) (tag L i) • P (m+1) i) from rfl,
          rectLoss_block _ _ _ _ _ (hP _) (tag L) (fun _ => t.val)]
        exact hf _
      unfold polar
      change (⨆ t : Ici (0:ℝ), ((-rectLoss μ r _ (L.level ∘ tag L) _ (fun i => t.val • P (m+1) i) : ℝ):EReal)) = _
      simp_rw [hr]
      exact (constant_sup f).trans (block_sup (fun _ _ => rfl) hpo)

end
end MuonOutlier.SpectralMatrixLimit
