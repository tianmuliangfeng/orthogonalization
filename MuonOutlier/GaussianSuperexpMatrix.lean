import MuonOutlier.GaussianSuperexpTails
import MuonOutlier.MatrixBlockObjectiveReduction

/-! Spectrum-uniform finite-width comparisons for the joint superexponential limit. -/
namespace MuonOutlier.GaussianSuperexp
open MeasureTheory ProbabilityTheory Set Filter MatrixBlockObjective BlockSymmetry Real
open scoped BigOperators Topology
noncomputable section

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def freeGain (a : Fin n → ℝ) (P : Fin n → F) (B : ℝ) : EReal :=
  ⨆ Q : Fin n → F, ((-rectLoss (law n) (1/sqrt n) B a P Q : ℝ) : EReal)

def polarGain (a : Fin n → ℝ) (P : Fin n → F) (B : ℝ) : EReal :=
  ⨆ t : Ici (0:ℝ), ((-rectLoss (law n) (1/sqrt n) B a P (fun i => (t:ℝ) • P i) : ℝ) : EReal)

theorem polar_le_free (a : Fin n → ℝ) (P : Fin n → F) (B : ℝ) : polarGain a P B ≤ freeGain a P B :=
  iSup_le fun t => le_iSup (fun Q : Fin n → F => ((-rectLoss (law n) (1/sqrt n) B a P Q : ℝ):EReal))
    (fun i => (t:ℝ) • P i)

theorem coordinate_hinge_lower {k w M : ℝ} (hk : 0 ≤ k) (hw : 0<w) (hM : w≤M)
    (n : ℕ) (hn : 0<n) (j : Fin n) (d : Fin n → ℝ) (hdj : d j=M) :
    ((k/sqrt n-1/w)*M) * ((gaussianReal 0 1).real (Icc k (k+1))) ≤
    ∫ x, hinge (1/sqrt n) ‖squareAct (diagBy id d) x‖ ∂law n := by
  let f := fun x : InputN n => hinge (1/sqrt n) ‖squareAct (diagBy id d) x‖
  let A := (fun x : InputN n => x j) ⁻¹' Icc k (k+1)
  let C := (k/sqrt n-1/w)*M
  have hs : 0 < sqrt (n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hI : Integrable f (law n) := square_hinge_integrable standard_integrable _ _
  have hpoint (x : InputN n) (hx : x ∈ A) : C ≤ f x := by
    have hxk : k≤x j := hx.1
    have hcoord := PiLp.norm_apply_le (squareAct (diagBy id d) x) j
    rw [squareAct_diag] at hcoord
    change ‖d j*x j‖ ≤ _ at hcoord
    rw [Real.norm_eq_abs,hdj,abs_of_nonneg (mul_nonneg (hw.le.trans hM) (hk.trans hxk))] at hcoord
    apply le_trans _ (le_max_left _ _)
    have hqw : 1 ≤ M/w := (one_le_div hw).mpr hM
    dsimp [C]
    calc
      _ = k*M/sqrt n - M/w := by ring
      _ ≤ (1/sqrt n)*‖squareAct (diagBy id d) x‖ - 1 := by
        have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hxk (hw.le.trans hM)).trans hcoord)
          (inv_nonneg.mpr hs.le)
        rw [one_div,div_eq_inv_mul (k*M),mul_comm k M]
        linarith only [h,hqw]
  have hmass : (law n).real A = (gaussianReal 0 1).real (Icc k (k+1)) := by
    rw [← coordinate_law j]
    simp only [measureReal_def,Measure.map_apply (show Measurable (fun x : InputN n => x j) by fun_prop) measurableSet_Icc]
    rfl
  have h1 := integral_mono_ae (integrable_const (μ := (law n).restrict A) C) hI.restrict
    ((ae_restrict_mem (measurableSet_Icc.preimage (show Measurable (fun x : InputN n => x j) by fun_prop))).mono hpoint)
  rw [setIntegral_const,smul_eq_mul,hmass] at h1
  have h2 : (∫ x in A, f x ∂law n) ≤ ∫ x, f x ∂law n :=
    setIntegral_le_integral hI (ae_of_all _ fun _ => le_max_right _ _)
  exact (mul_comm ..).le.trans (h1.trans h2)

/-- A uniform bound on all matrices as soon as the one-coordinate gate pays
for an update whose maximal scale is w or larger. -/
theorem free_upper (n : ℕ) (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (hsum : ∑ i,a i=1)
    (P : Fin n → F) (hP : Orthonormal ℝ P) (B w k : ℝ) (hB : 0≤B) (hw : 0<w) (hk : 0≤k)
    (hgate : 0 ≤ k / sqrt n - 1/w) (hpay : 1 ≤ B*(k/sqrt n-1/w)*
      (normalConstant*exp (-(k+1)^2/2))) :
    freeGain a P B ≤ (w:EReal) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  apply iSup_le
  intro Q
  obtain ⟨d,hd,hscore⟩ := block_competitor (law n) standard_integrable standard_invariant (1/sqrt n) B
    (by positivity) hB id a ha P hP Q
  change rectLoss (law n) _ B a P _ ≤ rectLoss (law n) _ B a P Q at hscore
  rw [rectLoss_block _ _ B a P hP id d] at hscore
  apply EReal.coe_le_coe_iff.mpr
  apply (neg_le_neg hscore).trans
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  let M := d j
  have hlin : ∑ i,a i*diagBy id d i i ≤ M := calc
    _ ≤ ∑ i, a i*M := by
      apply Finset.sum_le_sum
      intro i _
      simpa [diagBy] using mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ _)) (ha i)
    _ = M := by rw [← Finset.sum_mul,hsum,one_mul]
  unfold squareLoss
  by_cases hm : w≤M
  · let p := (gaussianReal 0 1).real (Icc k (k+1))
    have hp := gaussian_interval_lower k hk
    have hpaid : 1 ≤ B*(k/sqrt n-1/w)*p :=
      hpay.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hB hgate))
    have hpen := coordinate_hinge_lower hk hw hm n hn j d rfl
    have hm0 := hd j
    change 0 ≤ M at hm0
    change ((k / sqrt n - 1/w)*M)*p ≤ _ at hpen
    nlinarith only [hlin,mul_le_mul_of_nonneg_left hpaid hm0,mul_le_mul_of_nonneg_left hpen hB,hw]
  · have hnon : 0 ≤ ∫ x, hinge (1/sqrt n) ‖squareAct (diagBy id d) x‖ ∂law n :=
      integral_nonneg (fun _ => le_max_right _ _)
    linarith [mul_nonneg hB hnon]

theorem polar_at (n : ℕ) (a : Fin n → ℝ) (hsum : ∑ i,a i=1)
    (P : Fin n → F) (hP : Orthonormal ℝ P) (B t : ℝ) (ht : 0≤t) :
    (-rectLoss (law n) (1/sqrt n) B a P (fun i => t • P i)) =
      t-B*(∫ x, hinge (1/sqrt n) (t*‖x‖) ∂law n) := by
  have hrad (x : InputN n) : ‖act (fun i => t • P i) x‖=t*‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp
    rw [frame_norm_sq P hP (fun _ => t),mul_pow,EuclideanSpace.real_norm_sq_eq]
    simp [mul_pow,Finset.mul_sum,mul_comm]
  unfold rectLoss
  simp only [hrad,real_inner_smul_right,real_inner_self_eq_norm_sq,hP.norm_eq_one,
    one_pow,mul_one,← Finset.sum_mul,hsum,one_mul]
  ring

end
end MuonOutlier.GaussianSuperexp

