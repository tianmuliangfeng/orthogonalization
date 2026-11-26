import MuonOutlier.ModerateMeans
import MuonOutlier.ModerateRadialMean

/-! Finite-width upper bounds for full rectangular matrix gains. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real GaussianDirection SpectralBlockLaw
open SpectralSequence SpectralMatrixLimit MatchedMatrix MatrixBlockObjective BlockSymmetry BlockDual
open scoped BigOperators
noncomputable section
variable {J F : Type*} [Fintype J] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The minimum chi mean appearing at the current width. -/
def minMean {n : ℕ} [Nonempty J] (L : Layout J n) := Finset.univ.inf' Finset.univ_nonempty (fun j => meanRadius (L.size j))

theorem radius_pos {n : ℕ} (hn : 0<n) : 0 < meanRadius n := by
  rw [meanRadius_gamma hn]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact div_pos (mul_pos (sqrt_pos.mpr (by positivity)) (Gamma_pos_of_pos (by positivity))) (Gamma_pos_of_pos (by positivity))

theorem minMean_pos {m : ℕ} [Nonempty J] (L : Layout J (m+1)) (hk : ∀ j, 0<L.size j) :
    0 < minMean L := (Finset.lt_inf'_iff _).mpr (fun j _ => radius_pos (hk j))

theorem linear_le_rms {m : ℕ} (L : Layout J (m+1)) (hk : ∀ j, 0<L.size j) (y : J → ℝ) :
    gain (share L) y ≤ coefficient L * blockRMS L y := by
  have hθ j : 0 < fraction L j := div_pos (Nat.cast_pos.mpr (hk j)) (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hC2 : (coefficient L)^2 = dualSq (share L) (fraction L) :=
    Real.sq_sqrt (Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hθ j).le))
  have hR2 : (blockRMS L y)^2 = energy (fraction L) y :=
    Real.sq_sqrt (Finset.sum_nonneg (fun j _ => mul_nonneg (hθ j).le (sq_nonneg _)))
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => share L j/sqrt (fraction L j)) (fun j => sqrt (fraction L j)*y j)
  have he j : share L j/sqrt (fraction L j)*(sqrt (fraction L j)*y j) = share L j*y j := by
    field_simp [(sqrt_pos.mpr (hθ j)).ne']
  simp_rw [he,div_pow,mul_pow,Real.sq_sqrt (hθ _).le] at H
  change (gain (share L) y)^2 ≤ dualSq (share L) (fraction L)*energy (fraction L) y at H
  rw [← hC2,← hR2,← mul_pow] at H
  have hn : 0 ≤ coefficient L * blockRMS L y := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  nlinarith

/-- Use the two affine lower bounds on the positive part and the budget
condition to eliminate the arbitrary trial RMS. -/
theorem slope_bound {C R a ρ B H G : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hs : C*ρ/a ≤ B) (h0 : 0 ≤ H) (hm : R*a ≤ ρ*(H+1))
    (hg : G ≤ C*R) : G-B*H ≤ C*ρ/a := by
  have hmul := mul_le_mul_of_nonneg_left hm hC
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hs) h0
  apply (le_div_iff₀ ha).mpr
  nlinarith [mul_le_mul_of_nonneg_right hg ha.le]

theorem hinge_mean_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → ℝ} (hi : Integrable A μ) :
    let H := ∫ x, max (A x-1) 0 ∂μ
    0 ≤ H ∧ (∫ x, A x ∂μ) ≤ H+1 := by
  have hh : Integrable (fun x => max (A x-1) 0) μ := (hi.sub (integrable_const 1)).sup (integrable_const 0)
  have hl := integral_mono (hi.sub (integrable_const 1)) hh (fun x => le_max_left (A x-1) 0)
  change (∫ x, A x-1 ∂μ) ≤ _ at hl
  rw [integral_sub hi (integrable_const 1)] at hl
  simp only [integral_const,probReal_univ,one_smul] at hl
  exact ⟨integral_nonneg (fun x => le_max_right _ _), by linarith⟩

/-- Transfer the first-moment bound to every current-width block update,
for both input laws. The cap on the linear score is exact at the trial RMS. -/
theorem block_score_upper {m : ℕ} [Nonempty J] (L : Layout J (m+1)) (hk : ∀ j, 0<L.size j)
    (y : J → ℝ) {B : ℝ} :
    let n := ((m+1:ℕ):ℝ); let C := coefficient L; let a := minMean L
    let R := meanRadius (m+1); let A := diagBy (tag L) y
    (C/a ≤ B → -squareLoss (stdGaussian (Space m)) (1/sqrt n) B (L.level ∘ tag L) A ≤ C/a) ∧
    (C*R/a ≤ B → -squareLoss (ambientSphere (m+1)) 1 B (L.level ∘ tag L) A ≤ C*R/a) := by
  let n := ((m+1:ℕ):ℝ)
  let A := diagBy (tag L) y
  let q := ShellMatrix.update (columns A)
  have hq (g) : q g = squareAct A g := by rw [squareAct_columns]; exact ShellMatrix.update_apply _ _
  let a := minMean L
  let C := coefficient L
  let R := blockRMS L y
  let ρ := meanRadius (m+1)
  have ha := minMean_pos L hk
  have hρ : 0 < ρ := radius_pos (Nat.succ_pos m)
  have hC : 0 ≤ C := sqrt_nonneg _
  have hmean := gaussian_displacement_mean L hk y a (fun j => Finset.inf'_le _ (Finset.mem_univ j))
  let U := fun g : Space m => (sqrt n)⁻¹*‖q g‖
  let V := fun g : Space m => ‖q g‖
  have hu : Integrable U (stdGaussian (Space m)) :=
    ((q.integrable_comp (IsGaussian.integrable_id (μ:=stdGaussian (Space m)))).norm.const_mul _)
  have hv : Integrable V (ambientSphere (m+1)) := (q.integrable_comp ambientSphere_integrable).norm
  have hsum := linear_le_rms L hk y
  rw [show (∫ g, (sqrt (m+1:ℕ))⁻¹*‖squareAct (diagBy (tag L) y) g‖ ∂stdGaussian (Space m)) = ∫ g, U g ∂stdGaussian (Space m) by simp only [U,hq,A,n]] at hmean
  have hs : R*a ≤ ρ * ∫ g, V g ∂ambientSphere (m+1) := hmean.trans_eq (gaussian_norm_mean_eq q)
  obtain ⟨hu0,hu1⟩ := hinge_mean_bounds hu
  obtain ⟨hv0,hv1⟩ := hinge_mean_bounds hv
  constructor
  · intro hb
    have h := slope_bound (ρ:=1) hC ha (by simpa using hb) hu0
      (by simpa only [one_mul] using hmean.trans hu1) hsum
    simpa only [squareLoss,trace_blocks,hinge,U,hq,A,n,one_div,mul_one,neg_sub] using h
  · intro hb
    have h := slope_bound hC ha hb hv0
      (hs.trans (mul_le_mul_of_nonneg_left hv1 hρ.le)) hsum
    simpa only [squareLoss,trace_blocks,hinge,V,hq,A,one_mul,neg_sub] using h

theorem free_upper {m : ℕ} [Nonempty J] (L : Layout J (m+1)) (hk : ∀ j, 0<L.size j)
    (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) {B : ℝ} (hB : 0 ≤ B) :
    let n := ((m+1:ℕ):ℝ); let C := coefficient L; let a := minMean L; let ρ := meanRadius (m+1)
    (C/a ≤ B → free (stdGaussian (Space m)) (1/sqrt n) B L P ≤ (C/a:ℝ)) ∧
    (C*ρ/a ≤ B → free (ambientSphere (m+1)) 1 B L P ≤ (C*ρ/a:ℝ)) := by
  constructor
  · intro hb
    rw [free, gaussian_matrix_value _ hB _ _ L.level_nonneg _ hP]
    apply iSup_le
    intro d
    exact EReal.coe_le_coe_iff.mpr ((block_score_upper (B:=B) L hk d.val).1 hb)
  · intro hb
    rw [free, sphere_matrix_value _ hB _ _ L.level_nonneg _ hP]
    apply iSup_le
    intro d
    exact EReal.coe_le_coe_iff.mpr ((block_score_upper (B:=B) L hk d.val).2 hb)

theorem polar_upper_from_mean {m : ℕ} (μ : Measure (Space m)) [IsProbabilityMeasure μ]
    (scale B u : ℝ) (hu : 0 < u) (hBudget : 1/u ≤ B)
    (hμ : Integrable id μ) (huμ : (∫ g, scale*‖g‖ ∂μ) = u)
    (L : Layout J (m+1)) (hs : ∑ j, share L j = 1) (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) :
    polar μ scale B L P ≤ ((1/u : ℝ):EReal) := by
  have hsum : ∑ i, (L.level ∘ tag L) i=1 := by
    rw [← L.index.sum_comp (fun i => (L.level ∘ tag L) i),Fintype.sum_sigma]
    simpa [tag,nsmul_eq_mul,share] using hs
  apply iSup_le
  intro t
  let A := fun g : Space m => scale*(t.val*‖g‖)
  have hi : Integrable A μ := (hμ.norm.const_mul t.val).const_mul scale
  obtain ⟨h0,h1⟩ := hinge_mean_bounds hi
  have he : (∫ g, A g ∂μ) = t.val*u := by
    rw [← huμ, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by unfold A; ring
  rw [he] at h1
  have h := slope_bound (C:=1) (R:=t.val) (a:=u) (ρ:=1) (G:=t.val)
    zero_le_one hu (by simpa using hBudget) h0 (by simpa using h1) (by simp)
  have hn (g : Space m) : ‖act (fun i => t.val • P i) g‖ = t.val*‖g‖ := by
    have H := frame_norm_sq P hP (fun _ => t.val) g
    simp only [mul_pow,← Finset.sum_mul,← EuclideanSpace.real_norm_sq_eq] at H
    have H' : ‖act (fun i => t.val • P i) g‖^2 = (t.val*‖g‖)^2 := by rw [H,mul_pow,mul_comm]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg t.property (norm_nonneg _))).mp H'
  apply EReal.coe_le_coe_iff.mpr
  simp only [rectLoss,hn,hinge, real_inner_smul_right,real_inner_self_eq_norm_sq,hP.norm_eq_one,
    one_pow,mul_one,← Finset.sum_mul,hsum,one_mul,neg_sub]
  simpa only [A,one_mul] using h

theorem polar_upper {m : ℕ} (L : Layout J (m+1)) (hs : ∑ j, share L j=1)
    (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) (B : ℝ) :
    let n := ((m+1:ℕ):ℝ); let ρ := meanRadius (m+1)
    (1/ρ ≤ B → polar (stdGaussian (Space m)) (1/sqrt n) B L P ≤ ((1/ρ:ℝ):EReal)) ∧
    (1 ≤ B → polar (ambientSphere (m+1)) 1 B L P ≤ (1:EReal)) := by
  have hS : (∫ g, ‖g‖ ∂ambientSphere (m+1)) = 1 := by
    rw [ambientSphere,integral_map measurable_subtype_coe.aemeasurable continuous_norm.aestronglyMeasurable]
    simp [SphereGain.Direction]
  have hG := gaussian_norm_mean_eq (ContinuousLinearMap.id ℝ (Space m))
  simp only [ContinuousLinearMap.id_apply,hS,mul_one] at hG
  constructor
  · intro hb
    exact polar_upper_from_mean _ _ _ _ (radius_pos (Nat.succ_pos m)) hb
      (IsGaussian.integrable_id (μ:=stdGaussian (Space m))) (by simpa only [one_div] using hG) L hs P hP
  · intro hb
    simpa using polar_upper_from_mean _ 1 B 1 zero_lt_one (by simpa using hb)
      ambientSphere_integrable (by simpa using hS) L hs P hP

end
end MuonOutlier.Moderate
