import MuonOutlier.MatrixBlockObjectiveReduction

/-! Block-dependent output curvature in singular coordinates, Appendix A. -/
namespace MuonOutlier.DirectionalProjection
open MeasureTheory MatrixBlockObjective BlockSymmetry Set
open scoped BigOperators
noncomputable section

variable {ι J F : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J] [Fintype J]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Squared length of the projection of the input onto block j. -/
def mass (tag : ι → J) (j : J) (x : Input ι) : ℝ :=
  ∑ i, if tag i = j then (x i)^2 else 0

/-- Projection onto the normalized input direction in output block j.
The zero block contributes zero because division in ℝ is total. -/
def amplitude (tag : ι → J) (j : J) (A : Square ι) (x : Input ι) : ℝ :=
  (∑ i, if tag i = j then x i * squareAct A x i else 0) / Real.sqrt (mass tag j x)

def charge (μ : Measure (Input ι)) (tag : ι → J) (weights : J → ℝ) (A : Square ι) : ℝ :=
  ∑ j, weights j * ∫ x, (amplitude tag j A x)^2 ∂μ

omit [DecidableEq ι] [Fintype J] in
theorem amplitude_bound (tag : ι → J) (j : J) (A : Square ι) (x : Input ι) :
    amplitude tag j A x ^ 2 ≤ ∑ i, (squareAct A x i)^2 := by
  let v (i : ι) := if tag i = j then x i else 0
  have he : mass tag j x = ∑ i, v i ^ 2 := by
    unfold mass
    exact Finset.sum_congr rfl fun i _ => by by_cases h : tag i = j <;> simp [v,h]
  have ha : amplitude tag j A x = (∑ i, v i * squareAct A x i) / Real.sqrt (mass tag j x) := by
    unfold amplitude
    congr 1
    exact Finset.sum_congr rfl fun i _ => by by_cases h : tag i = j <;> simp [v,h]
  rw [ha, div_pow, Real.sq_sqrt (he ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _), he]
  by_cases h : (∑ i, v i ^ 2) = 0
  · simp [h, Finset.sum_nonneg fun i _ => sq_nonneg (squareAct A x i)]
  · apply (div_le_iff₀ (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h))).mpr
    simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun i => squareAct A x i)

omit [DecidableEq ι] [Fintype J] in
theorem amplitude_measurable (tag : ι → J) (j : J) (A : Square ι) :
    Measurable (amplitude tag j A) := by
  unfold amplitude mass
  apply Measurable.div
  · exact Finset.measurable_sum _ fun i _ => by by_cases h : tag i = j <;> simp only [h,ite_true,ite_false] <;> fun_prop
  · apply Continuous.measurable
    apply Real.continuous_sqrt.comp
    apply continuous_finsetSum
    intro i _
    by_cases h : tag i = j <;> simp only [h,ite_true,ite_false] <;> fun_prop

omit [DecidableEq ι] [Fintype J] in
theorem amplitude_integrable_sq {μ : Measure (Input ι)}
    (h2 : ∀ i, Integrable (fun x : Input ι => (x i)^2) μ)
    (tag : ι → J) (j : J) (A : Square ι) :
    Integrable (fun x => amplitude tag j A x ^ 2) μ := by
  have hrow (i : ι) : Integrable (fun x : Input ι => (squareAct A x i)^2) μ := by
    let c := ∑ k, (A i k)^2
    have hb := (integrable_finsetSum Finset.univ fun k _ => h2 k).const_mul c
    apply hb.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun k => x k)
  apply (integrable_finsetSum Finset.univ fun i _ => hrow i).mono'
    ((amplitude_measurable tag j A).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact amplitude_bound tag j A x

omit [DecidableEq ι] [Fintype J] in
theorem amplitude_linear (tag : ι → J) (j : J) (A B : Square ι) (u v : ℝ) (x : Input ι) :
    amplitude tag j (u • A + v • B) x = u * amplitude tag j A x + v * amplitude tag j B x := by
  have hr i : squareAct (u • A + v • B) x i = u * squareAct A x i + v * squareAct B x i := by
    change (∑ k, (u*A i k + v*B i k)*x k) = _
    simp [squareAct,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  unfold amplitude
  simp only [hr,←mul_div_assoc,←add_div,Finset.mul_sum,←Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by by_cases h : tag i = j <;> simp [h] <;> ring

omit [DecidableEq ι] in
theorem charge_convex {μ : Measure (Input ι)} (h2 : ∀ i, Integrable (fun x : Input ι => (x i)^2) μ)
    (tag : ι → J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ConvexOn ℝ univ (charge μ tag w) := by
  refine ⟨convex_univ,?_⟩
  intro A _ B _ u v hu hv huv
  change _ ≤ u * _ + v * _
  unfold charge
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := integral_mono (amplitude_integrable_sq h2 tag j (u • A + v • B))
    (((amplitude_integrable_sq h2 tag j A).const_mul u).add ((amplitude_integrable_sq h2 tag j B).const_mul v))
    (fun x => by
      rw [amplitude_linear]
      change _ ≤ u * _ + v * _
      nlinarith only [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (amplitude tag j A x-amplitude tag j B x)),
        congrArg (fun z : ℝ => z*(u*(amplitude tag j A x)^2+v*(amplitude tag j B x)^2)) huv])
  change (∫ x, _ ∂μ) ≤ ∫ x, u*_+v*_ ∂μ at h
  rw [integral_add ((amplitude_integrable_sq h2 tag j A).const_mul u)
    ((amplitude_integrable_sq h2 tag j B).const_mul v),integral_const_mul,integral_const_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h (hw j)]

omit [Fintype J] in
theorem amplitude_aligned (tag : ι → J) (j : J) (y : J → ℝ) (x : Input ι) :
    amplitude tag j (diagBy tag y) x ^ 2 = (y j)^2 * mass tag j x := by
  have hm : 0 ≤ mass tag j x := Finset.sum_nonneg fun i _ => by split <;> positivity
  have hn : (∑ i, if tag i = j then x i * squareAct (diagBy tag y) x i else 0) = y j * mass tag j x := by
    rw [mass,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : tag i = j <;> simp [squareAct_diag,h] <;> ring
  unfold amplitude
  rw [hn,div_pow,Real.sq_sqrt hm,mul_pow]
  by_cases h : mass tag j x = 0
  · simp [h]
  · field_simp

theorem charge_aligned {μ : Measure (Input ι)} (h2 : ∀ i, Integrable (fun x : Input ι => (x i)^2) μ)
    (tag : ι → J) (w y : J → ℝ) :
    charge μ tag w (diagBy tag y) =
      ∑ j, w j * (y j)^2 * (∑ i, if tag i = j then ∫ x : Input ι, (x i)^2 ∂μ else 0) := by
  unfold charge
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [amplitude_aligned,integral_const_mul,mass]
  rw [integral_finsetSum]
  · rw [←mul_assoc]
    apply congrArg (fun z : ℝ => w j * (y j)^2 * z)
    exact Finset.sum_congr rfl fun i _ => by by_cases h : tag i = j <;> simp [h]
  · intro i _
    by_cases h : tag i = j <;> simp [h,h2]

theorem charge_sign {μ : Measure (Input ι)} (hrot : Invariant μ)
    (tag : ι → J) (w : J → ℝ) (p : ι) (A : Square ι) :
    charge μ tag w (signConj p A) = charge μ tag w A := by
  let flip := fun i : ι => if i=p then LinearIsometryEquiv.neg ℝ (E := ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ
  let e := LinearIsometryEquiv.piLpCongrRight 2 flip
  have he (x : Input ι) (i : ι) : (e x) i = sign p i*x i := by
    change flip i (x i) = _
    by_cases h : i=p <;> simp [flip,sign,h]
  have ha (x : Input ι) (i : ι) : squareAct (signConj p A) x i = sign p i * squareAct A (e x) i := by
    change (∑ k, (sign p i*sign p k*A i k)*x k) = sign p i*(∑ k,A i k*(e x) k)
    simp only [he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have heq (j : J) (x : Input ι) : amplitude tag j (signConj p A) x = amplitude tag j A (e x) := by
    unfold amplitude
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      by_cases h : tag i = j <;> simp [h,ha,he,mul_left_comm,mul_assoc]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i=p <;> simp [he,sign,h]
  unfold charge
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [heq]
  rw [← integral_map e.continuous.measurable.aemeasurable
    ((amplitude_measurable tag j A).pow_const 2).aestronglyMeasurable,hrot]

theorem charge_perm {μ : Measure (Input ι)} (hrot : Invariant μ)
    (tag : ι → J) (w : J → ℝ) (π : Equiv.Perm ι) (hπ : ∀ i, tag (π i) = tag i)
    (A : Square ι) : charge μ tag w (permConj π A) = charge μ tag w A := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
  have he (x : Input ι) (i : ι) : (e x) (π i) = x i := by
    change x (π.symm (π i)) = _
    simp
  have ha (x : Input ι) (i : ι) : squareAct (permConj π A) x i = squareAct A (e x) (π i) := by
    change (∑ j,A (π i) (π j)*x j) = ∑ j,A (π i) j*x (π.symm j)
    simpa using Equiv.sum_comp π (fun j => A (π i) j*x (π.symm j))
  have heq (j : J) (x : Input ι) : amplitude tag j (permConj π A) x = amplitude tag j A (e x) := by
    unfold amplitude mass
    congr 1
    · simpa only [hπ,he,ha] using Equiv.sum_comp π
        (fun i => if tag i=j then (e x) i * squareAct A (e x) i else 0)
    · congr 1
      simpa only [hπ,he] using Equiv.sum_comp π (fun i => if tag i=j then ((e x) i)^2 else 0)
  unfold charge
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [heq]
  rw [← integral_map e.continuous.measurable.aemeasurable
    ((amplitude_measurable tag j A).pow_const 2).aestronglyMeasurable,hrot]

/-- In right singular coordinates the component of Qx in the jth normalized
output direction only involves the entries of the compressed matrix. -/
def loss (μ : Measure (Input ι)) (scale B : ℝ) (tag : ι → J) (a w : J → ℝ)
    (P Q : ι → F) := rectLoss μ scale B (a ∘ tag) P Q + charge μ tag w (compress P Q)

theorem block_reduction {μ : Measure (Input ι)} [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (h2 : ∀ i, Integrable (fun x : Input ι => (x i)^2) μ)
    (hrot : Invariant μ) (scale B : ℝ) (hs : 0≤scale) (hB : 0≤B)
    (tag : ι → J) (a w : J → ℝ) (ha : ∀ j, 0≤a j) (hw : ∀ j, 0≤w j)
    (P : ι → F) (hP : Orthonormal ℝ P) :
    (⨆ Q, ((-loss μ scale B tag a w P Q : ℝ) : EReal)) =
    ⨆ d : {d : J → ℝ // ∀ j, 0≤d j}, ((-(squareLoss μ scale B (a ∘ tag) (diagBy tag d.val)
      + ∑ j, w j * (d.val j)^2 * (∑ i, if tag i = j then ∫ x : Input ι, (x i)^2 ∂μ else 0)) : ℝ) : EReal) := by
  let L := squareLoss μ scale B (a ∘ tag) + charge μ tag w
  have hc : ConvexOn ℝ univ L := (squareLoss_convex μ hi scale B hs hB _).add (charge_convex h2 tag w hw)
  apply le_antisymm <;> apply iSup_le
  · intro Q
    obtain ⟨d,hd⟩ := reduce_to_blocks tag L hc
      (fun p A => by dsimp [L]; rw [squareLoss_sign hrot,charge_sign hrot])
      (fun π hπ A => by dsimp [L]; rw [squareLoss_perm hrot _ _ tag a π hπ,charge_perm hrot tag w π hπ])
      (compress P Q)
    apply le_iSup_of_le (⟨fun j => |d j|,fun j => abs_nonneg _⟩ : {d : J → ℝ // ∀ j, 0≤d j})
    apply EReal.coe_le_coe_iff.mpr
    apply neg_le_neg
    change squareLoss _ _ _ _ _ + charge _ _ _ _ ≤ squareLoss _ _ _ _ _ + charge _ _ _ _ at hd
    rw [charge_aligned h2 tag w d] at hd
    simp only [sq_abs]
    exact (add_le_add (diag_loss_abs_le μ scale B tag a ha d) le_rfl).trans
      (hd.trans (add_le_add (compression_loss_le μ hi scale B hs hB _ P Q hP) le_rfl))
  · intro d
    apply le_iSup_of_le (fun i => d.val (tag i) • P i)
    have he : compress P (fun i => d.val (tag i) • P i) = diagBy tag d.val := by
      funext i j
      unfold compress diagBy
      rw [real_inner_smul_right,orthonormal_iff_ite.mp hP]
      by_cases h : i=j <;> simp [h]
    rw [loss,he,charge_aligned h2, rectLoss_block μ scale B _ P hP]

end
end MuonOutlier.DirectionalProjection
