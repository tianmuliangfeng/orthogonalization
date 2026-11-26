import MuonOutlier.DirectionalLaws

/-! Output quarter-turns within even-dimensional singular blocks. -/
namespace MuonOutlier.DirectionalRotation
open Set MeasureTheory MatrixBlockObjective SpectralSequence BlockSymmetry DirectionalProjection DirectionalLaws
open scoped BigOperators
noncomputable section
variable {n : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem pairs (L : Layout J n) (he : ∀ j, Even (L.size j)) :
    ∃ (π : Equiv.Perm (Fin n)) (s : Fin n → ℝ), (∀ i, π (π i) = i) ∧
    (∀ i, tag L (π i) = tag L i) ∧ (∀ i, s (π i) = -s i) ∧ (∀ i, s i ^ 2 = 1) := by
  classical
  choose k hk using he
  let a (j : J) : Fin (k j) × Fin 2 ≃ Fin (L.size j) :=
    finProdFinEquiv.trans (finCongr (by rw [hk j]; omega))
  let e := (Equiv.sigmaCongrRight a).trans L.index
  let flip : (Σ j, Fin (k j) × Fin 2) ≃ (Σ j, Fin (k j) × Fin 2) :=
    Equiv.sigmaCongrRight fun _ => Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)
  let π := (e.symm.trans flip).trans e
  let s (i : Fin n) : ℝ := if (e.symm i).2.2 = 0 then 1 else -1
  have hπ (z) : π (e z) = e (flip z) := by simp [π]
  refine ⟨π,s,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨⟨j,p,b⟩,rfl⟩ := e.surjective i
    rw [hπ,hπ]
    fin_cases b <;> simp [flip]
  · intro i
    obtain ⟨⟨j,p,b⟩,rfl⟩ := e.surjective i
    rw [hπ]
    simp [e,tag,flip]
  · intro i
    obtain ⟨⟨j,p,b⟩,rfl⟩ := e.surjective i
    rw [hπ]
    unfold s
    rw [e.symm_apply_apply,e.symm_apply_apply]
    change (if Equiv.swap (0 : Fin 2) 1 b = 0 then (1:ℝ) else -1) = -(if b=0 then 1 else -1)
    fin_cases b <;> norm_num
  · intro i
    unfold s
    split <;> norm_num

private theorem rotated_action (P : Fin n → F) (hP : Orthonormal ℝ P) (π : Equiv.Perm (Fin n))
    (inv : ∀ i, π (π i) = i) (s : Fin n → ℝ) (t : ℝ) (x : Input (Fin n)) (i : Fin n) :
    squareAct (compress P (fun j => (t*s j) • P (π j))) x i = t*s (π i)*x (π i) := by
  change (∑ j, inner ℝ (P i) ((t*s j) • P (π j)) * x j) = _
  rw [Finset.sum_eq_single (π i)]
  · simp [real_inner_smul_right,inv,hP.norm_eq_one]
  · intro j _ hj
    have hne : i ≠ π j := by
      intro he
      exact hj (by rw [he,inv])
    simp [real_inner_smul_right,orthonormal_iff_ite.mp hP,hne]
  · simp

private theorem rotated_zero (L : Layout J n) (P : Fin n → F) (hP : Orthonormal ℝ P)
    (π : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (inv : ∀ i, π (π i) = i)
    (htags : ∀ i, tag L (π i)=tag L i) (hs : ∀ i, s (π i) = -s i)
    (t : ℝ) (x : Input (Fin n)) (j : J) :
    amplitude (tag L) j (compress P (fun i => (t*s i) • P (π i))) x = 0 := by
  let f (i : Fin n) : ℝ := if tag L i = j then x i * (t*s (π i)*x (π i)) else 0
  have ha (i : Fin n) : f (π i) = - f i := by
    by_cases h : tag L i=j <;> simp [f,htags,inv,h,hs] <;> ring
  have H := Equiv.sum_comp π f
  simp only [ha,Finset.sum_neg_distrib] at H
  have hz : ∑ i, f i = 0 := by linarith
  unfold amplitude
  simp only [rotated_action P hP π inv s t]
  change (∑ i, f i) / _ = 0
  rw [hz,zero_div]

/-- After cancellation of the first-order term between opposite signs,
the cost consists of the radial penalty and the directional charge. -/
def evenCost (H : ℝ → ℝ) (ε : ℝ) (L : Layout J n) (P : Fin n → F) (w : J → ℝ)
    (Q : Fin n → F) :=
  (∫ x, H ‖act Q x‖ ∂ambientSphere n) + ε/2 * charge (ambientSphere n) (tag L) w (compress P Q)

theorem even_block_contrast [NeZero n] (L : Layout J n) (he : ∀ j, Even (L.size j))
    (P : Fin n → F) (hP : Orthonormal ℝ P) :
    ∃ Q : Fin n → F, Orthonormal ℝ Q ∧
      (∀ t : ℝ, ∀ x, ‖act (fun i => t • Q i) x‖ = ‖act (fun i => t • P i) x‖) ∧
      ∀ (H : ℝ → ℝ) (ε t : ℝ) (w : J → ℝ),
        evenCost H ε L P w (fun i => t • Q i) - evenCost H ε L P w (fun i => t • P i) =
          -(ε*t^2/2) * ∑ j, w j*fraction L j := by
  obtain ⟨π,s,inv,htags,hs,hu⟩ := pairs L he
  let Q (i : Fin n) := s i • P (π i)
  have hQ : Orthonormal ℝ Q := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i=j
    · subst j
      change inner ℝ (s i • P (π i)) (s i • P (π i)) = _
      rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hP.norm_eq_one]
      simpa only [one_pow,mul_one,←sq,ite_true] using hu i
    · simp [Q,real_inner_smul_left,real_inner_smul_right,orthonormal_iff_ite.mp hP,h,π.injective.ne h]
  have normeq (t : ℝ) (x : Input (Fin n)) :
      ‖act (fun i => t • Q i) x‖ = ‖act (fun i => t • P i) x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((frame_norm_sq _ hQ _ x).trans (frame_norm_sq _ hP _ x).symm)
  refine ⟨Q,hQ,normeq,?_⟩
  intro H ε t w
  have hzero : charge (ambientSphere n) (tag L) w (compress P (fun i => t • Q i)) = 0 := by
    simp only [Q,smul_smul,charge,rotated_zero L P hP π s inv htags hs t]
    simp
  have hal : compress P (fun i => t • P i) = diagBy (tag L) (fun _ => t) := by
    funext i j
    simp [compress,diagBy,real_inner_smul_right,orthonormal_iff_ite.mp hP,mul_ite]
  simp only [evenCost,normeq,hzero,hal,charge_aligned (finite_inputs sphere_moment).2,sphere_moment,fraction_sum]
  have hsum : (∑ j, w j*t^2*fraction L j) = t^2*(∑ j, w j*fraction L j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

private def frameMap (P : Fin n → F) (hP : Orthonormal ℝ P) : Input (Fin n) →ₗᵢ[ℝ] F where
  toLinearMap := (ShellMatrix.update P).toLinearMap
  norm_map' x := by
    change ‖ShellMatrix.update P x‖ = ‖x‖
    rw [ShellMatrix.update_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa [EuclideanSpace.real_norm_sq_eq] using frame_norm_sq P hP (fun _=>1) x

private theorem transport [FiniteDimensional ℝ F] (P Q : Fin n → F)
    (hP : Orthonormal ℝ P) (hQ : Orthonormal ℝ Q) : ∃ O : F ≃ₗᵢ[ℝ] F, ∀ i, O (P i) = Q i := by
  let p := frameMap P hP
  let q := frameMap Q hQ
  let l := q.comp p.equivRange.symm.toLinearIsometry
  let O := LinearIsometryEquiv.ofSurjective l.extend
    (LinearMap.surjective_of_injective (f:=l.extend.toLinearMap) l.extend.injective)
  refine ⟨O,fun i => ?_⟩
  let x : Input (Fin n) := EuclideanSpace.single i 1
  have hp : p x = P i := congrFun (ShellMatrix.cols_update P) i
  have hq : q x = Q i := congrFun (ShellMatrix.cols_update Q) i
  change l.extend (P i) = Q i
  rw [← hp,← hq]
  change l.extend ((p.equivRange x : LinearMap.range p.toLinearMap) : F) = q x
  rw [LinearIsometry.extend_apply]
  change q (p.equivRange.symm (p.equivRange x)) = q x
  rw [p.equivRange.symm_apply_apply]

theorem even_block_rotation [FiniteDimensional ℝ F] [NeZero n]
    (L : Layout J n) (he : ∀ j, Even (L.size j)) (P : Fin n → F) (hP : Orthonormal ℝ P) :
    ∃ O : F ≃ₗᵢ[ℝ] F, ∀ (H : ℝ → ℝ) (ε t : ℝ) (w : J → ℝ),
      evenCost H ε L P w (fun i => t • O (P i)) - evenCost H ε L P w (fun i => t • P i) =
        -(ε*t^2/2) * ∑ j, w j*fraction L j := by
  obtain ⟨Q,hQ,_,hcost⟩ := even_block_contrast L he P hP
  obtain ⟨O,ho⟩ := transport P Q hP hQ
  exact ⟨O,by simpa only [ho] using hcost⟩

end
end MuonOutlier.DirectionalRotation
