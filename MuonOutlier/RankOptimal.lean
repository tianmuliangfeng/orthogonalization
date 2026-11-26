import MuonOutlier.RankGradient
/-! Ray and global optimality for the compact polar factor of a rectangular
rank-deficient matrix in its right singular basis. -/
namespace MuonOutlier.RankCoordinates
open Set Filter MeasureTheory ProbabilityTheory Real SphereGain ShellMatrix RankDeficient RankDerivative BetaMatrix
open scoped Topology BigOperators
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "U" => Update n F

theorem compact_column (A : Finset (Fin n)) (p : Fin n → F) {i : Fin n} (hi : i∈A) :
    cols (compactMap A p) i = p i := by
  simp [cols,compactMap,PiLp.single_apply,ite_smul,hi]

theorem pairing_compact (A : Finset (Fin n)) (p : Fin n → F) (hp : Orthonormal ℝ (fun i : A => p i.val))
    (σ : Fin n → ℝ) : gradient A p σ (compactMap A p) = ∑ i∈A, σ i := by
  rw [gradient_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : ‖p i‖=1 := hp.norm_eq_one ⟨i,hi⟩
  simp [compact_column A p hi,hi']

theorem gradient_proportional (A : Finset (Fin n)) (p : Fin n → F) (hp : Orthonormal ℝ (fun i : A => p i.val))
    (σ : Fin n → ℝ) (d : ℝ) :
    gradient A p σ=d • gradient A p (fun _=>1) ↔ ∀ i∈A, σ i=d := by
  constructor
  · intro he i hi
    let q j : F := if i=j then p i else 0
    have hv := congrArg (fun T : U →L[ℝ] ℝ => T (update q)) he
    have hi' : ‖p i‖=1 := hp.norm_eq_one ⟨i,hi⟩
    have hpt j : inner ℝ (p j) (q j) = if j=i then 1 else 0 := by
      by_cases h : j=i
      · subst j;simp [q,hi']
      · simp [q,h,Ne.symm h]
    simpa [gradient_apply,cols_update,hpt,mul_ite,hi] using hv
  · intro h
    ext D
    simp only [smul_apply,smul_eq_mul,gradient_apply,one_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => congrArg (fun v : ℝ => v*inner ℝ (p i) (cols D i)) (h i hi)

variable [FiniteDimensional ℝ F] [NeZero n]

theorem global_at_scale (A : Finset (Fin n)) (p : Fin n → F) (hp : Orthonormal ℝ (fun i : A => p i.val))
    (σ : Fin n → ℝ) {a b c t B : ℝ} (hc : 0<c) (ht : 0<t) (hB : 0<B)
    (H : (uniformSphere n).map (energy A)=betaMeasure a b) :
    (∀ Q : U, objective (gradient A p σ) B c (t • compactMap A p) ≤ objective (gradient A p σ) B c Q) ↔
      ∀ i∈A, σ i=B*(RankRay.rayMoment a b c t/A.card) := by
  rw [optimal_iff hc hB.le _ (no_kink H p hp hc ht),gradient_formula A p hp hc ht H,smul_smul]
  exact gradient_proportional A p hp σ _

theorem loss_on_ray_derivative (A : Finset (Fin n)) (hA : A.Nonempty) (p : Fin n → F)
    (hp : Orthonormal ℝ (fun i : A => p i.val)) (σ : Fin n → ℝ) {a b c t B : ℝ} (hc : 0<c) (ht : 0<t)
    (H : (uniformSphere n).map (energy A)=betaMeasure a b) :
    HasDerivAt (fun s : ℝ => objective (gradient A p σ) B c (s • compactMap A p))
      (B*RankRay.rayMoment a b c t - ∑ i∈A,σ i) t := by
  let P := compactMap A p
  have hd := (hinge_derivative hc (t • P) (no_kink H p hp hc ht)).2
  rw [gradient_formula A p hp hc ht H] at hd
  have hm := (hd.const_smul B).sub (gradient A p σ).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ=>s • P) P t := by simpa only [id_eq,one_smul] using! (hasDerivAt_id t).smul_const P
  have h := hm.comp_hasDerivAt t hline
  have hcard : (A.card:ℝ)≠0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  simpa [objective,Function.comp_def,P,pairing_compact A p hp,smul_eq_mul,hcard] using h

theorem ray_optimal (A : Finset (Fin n)) (hA : A.Nonempty) (p : Fin n → F)
    (hp : Orthonormal ℝ (fun i : A => p i.val)) (σ : Fin n → ℝ) {a b c t B : ℝ} (hc : 0<c) (ht : 0<t)
    (hB : 0<B) (H : (uniformSphere n).map (energy A)=betaMeasure a b) :
    (∀ s : ℝ, 0≤s → objective (gradient A p σ) B c (t • compactMap A p) ≤
      objective (gradient A p σ) B c (s • compactMap A p)) ↔ B*RankRay.rayMoment a b c t=∑ i∈A,σ i := by
  let P := compactMap A p
  have hd := loss_on_ray_derivative A hA p hp σ (B:=B) hc ht H
  constructor
  · intro hm
    have hmin : IsLocalMin (fun s : ℝ=>objective (gradient A p σ) B c (s • P)) t :=
      (eventually_ge_nhds ht).mono fun s hs => hm s hs
    exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)
  · intro he s _
    let d := B*(RankRay.rayMoment a b c t/A.card)
    have h := (global_at_scale A p hp (fun _=>d) hc ht hB H).mpr (fun _ _=>rfl) (s • P)
    have hsum : (∑ i∈A,d)=∑ i∈A,σ i := by
      rw [←he]
      simp [d,nsmul_eq_mul]
      field_simp [(Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA) : (A.card:ℝ)≠0)]
    simpa only [objective,map_smul,smul_eq_mul,P,pairing_compact A p hp,hsum] using h

/-- At the prescribed kink scale, the full Frechet derivative is the
negative gradient pairing. A strictly longer step achieves a smaller loss. -/
theorem prescribed_scale (A : Finset (Fin n)) (hA : A.Nonempty) (p : Fin n → F)
    (hp : Orthonormal ℝ (fun i : A => p i.val)) (σ : Fin n → ℝ) (hσ : ∀ i∈A,0<σ i)
    {a b c B : ℝ} (hc : 0<c) (H : (uniformSphere n).map (energy A)=betaMeasure a b) :
    let P := compactMap A p; let G := gradient A p σ
    HasFDerivAt (objective G B c) (-G) (c • P) ∧
      ∃ s>c, objective G B c (s • P) < objective G B c (c • P) := by
  have hd := (hinge_derivative hc (c • compactMap A p) (no_kink H p hp hc hc)).2
  rw [gradient_formula A p hp hc hc H,RankRay.ray_flat hc le_rfl,zero_div,zero_smul] at hd
  have hf := (hd.const_smul B).sub (gradient A p σ).hasFDerivAt
  refine ⟨by simpa only [objective,Pi.sub_def,Pi.smul_def,smul_eq_mul,smul_zero,zero_sub] using! hf,?_⟩
  have hr := loss_on_ray_derivative A hA p hp σ (B:=B) hc hc H
  rw [RankRay.ray_flat hc le_rfl,mul_zero,zero_sub] at hr
  have hneg := ((hasDerivAt_iff_tendsto_slope_left_right.mp hr).2).eventually
    (gt_mem_nhds (neg_lt_zero.mpr (Finset.sum_pos hσ hA)))
  obtain ⟨s,hs,hdiff⟩ := ((show ∀ᶠ s in 𝓝[>] c, c<s from self_mem_nhdsWithin).and hneg).exists
  exact ⟨s,hs,(slope_neg_iff_of_le hs.le).mp hdiff⟩

/-- A nonzero rank below the width corresponds to two nonempty blocks.
At the unique positive minimizing ray scale, full matrix optimality
holds exactly for equal positive singular values. -/
theorem compact_polar {m : ℕ} {I : Fin 2 → Type*} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (e : (Σ j,I j) ≃ Fin (m+1)) (p : Fin (m+1) → F)
    (hp : Orthonormal ℝ (fun i : upperBlock e => p i.val))
    (σ : Fin (m+1) → ℝ) (hσ : ∀ i∈upperBlock e,0<σ i) {c B : ℝ} (hc : 0<c) (hB : 0<B) :
    let A := upperBlock e; let τ := ∑ i∈A, σ i
    let a := (Fintype.card (I 0):ℝ)/2; let b := (Fintype.card (I 1):ℝ)/2
    let loss := objective (gradient A p σ) B c; let P := compactMap A p
    ((∃! t : ℝ, 0<t ∧ ∀ s : ℝ, 0≤s → loss (t • P) ≤ loss (s • P)) ↔
      τ < B*(∫ u, sqrt u ∂betaMeasure a b)) ∧
    (∀ t : ℝ, 0<t → B*RankRay.rayMoment a b c t=τ →
       ((∀ Q, loss (t • P) ≤ loss Q) ↔ ∀ i∈A,σ i=τ/A.card)) := by
  let A := upperBlock e
  let a := (Fintype.card (I 0):ℝ)/2
  let b := (Fintype.card (I 1):ℝ)/2
  have ha : 0<a := half_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hb : 0<b := half_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hA : A.Nonempty := Finset.univ_nonempty.map
  have hτ := Finset.sum_pos hσ hA
  have H := projection_law e
  refine ⟨?_,?_⟩
  · rw [← RankRay.unique_scale ha hb hc hB hτ]
    apply existsUnique_congr
    intro t
    exact and_congr_right fun ht => ray_optimal A hA p hp σ hc ht hB H
  · intro t ht he
    rw [global_at_scale A p hp σ hc ht hB H]
    simp only [A,← he,mul_div_assoc]
end
end MuonOutlier.RankCoordinates
