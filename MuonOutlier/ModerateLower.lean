import MuonOutlier.ModerateRadial
import MuonOutlier.SpectralMatrixValues

/-! Trial matrices for the finite-width gains in Proposition E.3. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory MatrixBlockObjective Real GaussianDirection MatchedMatrix
open QuadraticInterval SpectralSequence SpectralMatrixLimit WithLp ShellMatrix
open scoped BigOperators
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The trial update with singular scales x has controlled Gaussian and
sphere costs at the exact finite-width budget. -/
theorem trial_cost {m : ℕ} (P : Fin (m+1) → F) (hP : Orthonormal ℝ P)
    (x : Fin (m+1) → ℝ) {M B : ℝ} (hM : 0 < M) (hB : 1 < B)
    (hcap : ∀ i, |x i| ≤ M) (hs : ∑ i, (x i)^2 = (m+1:ℕ)) :
    let n := ((m+1:ℕ):ℝ)
    let d := M*sqrt (2*log B/n)
    let q := update (fun i => x i • P i)
    let err := M*sqrt (π/(2*n))
    B*(∫ g, max ((sqrt n)⁻¹*‖q g‖-1-d) 0 ∂stdGaussian (Space m)) ≤ err ∧
      B*(∫ g, max (meanRadius (m+1)*‖q g‖-1-d) 0 ∂ambientSphere (m+1)) ≤ err := by
  let n := ((m+1:ℕ):ℝ)
  let w := fun i => (x i)^2/n
  let ell := M^2/n
  let d := M*sqrt (2*log B/n)
  let q := update (fun i => x i • P i)
  have hn : 0 < n := by dsimp [n]; positivity
  have hBpos := zero_lt_one.trans hB
  have hlog := log_pos hB
  have hl : 0 < ell := div_pos (sq_pos_of_pos hM) hn
  have hd : 0 ≤ d := by unfold d; positivity
  have hcap' (i) : w i ≤ ell := by
    apply (div_le_div_iff_of_pos_right hn).mpr
    nlinarith [mul_self_le_mul_self (abs_nonneg (x i)) (hcap i),sq_abs (x i)]
  have hsum : ∑ i, w i = 1 := by dsimp [w]; rw [← Finset.sum_div,hs,div_self hn.ne']
  have he : d^2/(2*ell) = log B := by
    unfold d ell
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp [hM.ne',hn.ne']
  have h := weighted_chi_hinge w hl (fun i => div_nonneg (sq_nonneg _) hn.le)
    hcap' hsum hBpos hd he
  have heq (g : Fin (m+1) → ℝ) : (sqrt n)⁻¹*‖q (toLp 2 g)‖ = sqrt (raw w g) := by
    have hsq : ((sqrt n)⁻¹*‖q (toLp 2 g)‖)^2 = raw w g := by
      rw [mul_pow,inv_pow,Real.sq_sqrt hn.le, show ‖q (toLp 2 g)‖^2 = _ from (by rw [show q (toLp 2 g) = _ from update_apply _ _,frame_norm_sq P hP x])]
      unfold raw w
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by change n⁻¹*(g i*x i)^2 = x i^2/n*g i^2; ring)
    rw [← hsq,Real.sqrt_sq (by positivity)]
  have herr : sqrt (π*ell/2) = M*sqrt (π/(2*n)) := by
    rw [show π*ell/2 = M^2*(π/(2*n)) by unfold ell; ring,sqrt_mul (sq_nonneg _),Real.sqrt_sq hM.le]
  have hG : B*(∫ g, max ((sqrt n)⁻¹*‖q g‖-1-d) 0 ∂stdGaussian (Space m)) ≤ M*sqrt (π/(2*n)) := by
    have hm : Continuous (fun g => max ((sqrt n)⁻¹*‖q g‖-1-d) 0) :=
      (((continuous_const.mul q.continuous.norm).sub continuous_const).sub continuous_const).max continuous_const
    rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) hm.aestronglyMeasurable]
    simpa only [heq,herr,normals] using h
  have hS := sphere_hinge_le_gaussian q (1+d)
  simp_rw [show ∀ a : ℝ, a-(1+d) = a-1-d by intro a; ring] at hS
  exact ⟨hG,(mul_le_mul_of_nonneg_left hS hBpos.le).trans hG⟩

/-- For either input law, the explicitly rescaled singular frame attains
the lower estimate whenever its undiscounted hinge meets the tail budget. -/
theorem trial_gain {n : ℕ} (μ : Measure (Input (Fin n))) (scale B ρ d err : ℝ)
    (a x : Fin n → ℝ) (P : Fin n → F) (hP : Orthonormal ℝ P)
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ)
    (hc : B*(∫ g, max (scale*(ρ*‖update (fun i => x i • P i) g‖)-1-d) 0 ∂μ) ≤ err) :
    (ρ*(∑ i, a i*x i)-err)/(1+d) ≤
      -rectLoss μ scale B a P (fun i => (ρ/(1+d)*x i) • P i) := by
  let Q := fun i => x i • P i
  let h := 1+d
  have hh : 0 < h := by unfold h; linarith
  have hrs : 0 ≤ ρ/h := div_nonneg hρ hh.le
  have hscale (g : Input (Fin n)) : act (fun i => (ρ/h*x i) • P i) g =
      (ρ/h) • update Q g := by
    rw [update_apply,act,act,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by unfold Q; simp only [smul_smul]; congr 1; ring)
  have hcost (g : Input (Fin n)) : hinge scale ‖act (fun i => (ρ/h*x i) • P i) g‖ =
      max (scale*(ρ*‖update Q g‖)-1-d) 0 / h := by
    rw [hscale,norm_smul,Real.norm_of_nonneg hrs,hinge]
    rw [← max_div_div_right hh.le,zero_div]
    congr 1
    unfold h
    field_simp
    ring
  have hlin : ∑ i, a i * inner ℝ (P i) ((ρ/h*x i) • P i) = ρ/h*(∑ i, a i*x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp [real_inner_smul_right,hP.norm_eq_one]; ring)
  change _ ≤ -rectLoss μ scale B a P (fun i => (ρ/h*x i) • P i)
  rw [rectLoss,hlin]
  simp_rw [hcost]
  rw [integral_div]
  change (ρ*_-err)/h ≤ _
  apply (div_le_iff₀ hh).mpr
  have he : -(B*((∫ g, max (scale*(ρ*‖update Q g‖)-1-d) 0 ∂μ)/h)-ρ/h*(∑ i, a i*x i))*h =
      ρ*(∑ i, a i*x i) - B*(∫ g, max (scale*(ρ*‖update Q g‖)-1-d) 0 ∂μ) := by field_simp [hh.ne']; ring
  rw [he]
  exact sub_le_sub_left hc _

/-- Both explicit rectangular trial matrices satisfy the finite-width lower
bound at all budgets B>1. -/
theorem trial_matrix_pair {m : ℕ} (a x : Fin (m+1) → ℝ) (P : Fin (m+1) → F)
    (hP : Orthonormal ℝ P) {M B : ℝ} (hM : 0 < M) (hB : 1 < B)
    (hcap : ∀ i, |x i| ≤ M) (hs : ∑ i, (x i)^2 = (m+1:ℕ)) :
    let n := ((m+1:ℕ):ℝ)
    let d := M*sqrt (2*log B/n)
    let err := M*sqrt (π/(2*n))
    let C := ∑ i, a i*x i
    let μ := meanRadius (m+1)
    (C-err)/(1+d) ≤ -rectLoss (stdGaussian (Space m)) (1/sqrt n) B a P
      (fun i => (1/(1+d)*x i) • P i) ∧
    (μ*C-err)/(1+d) ≤ -rectLoss (ambientSphere (m+1)) 1 B a P
      (fun i => (μ/(1+d)*x i) • P i) := by
  let n := ((m+1:ℕ):ℝ)
  let d := M*sqrt (2*log B/n)
  let err := M*sqrt (π/(2*n))
  let μ := meanRadius (m+1)
  have hd : 0 ≤ d := by unfold d; positivity
  have hμ : 0 ≤ μ := by
    unfold μ meanRadius
    exact integral_nonneg (fun _ => div_nonneg (norm_nonneg _) (sqrt_nonneg _))
  obtain ⟨hG,hS⟩ := trial_cost P hP x hM hB hcap hs
  constructor
  · simpa only [one_mul] using (trial_gain (stdGaussian (Space m)) (1/sqrt n) B 1 d err a x P hP hd
      zero_le_one (by simpa only [one_div,one_mul] using hG))
  · exact trial_gain (ambientSphere (m+1)) 1 B μ d err a x P hP hd hμ
      (by simpa only [one_mul] using hS)

end
end MuonOutlier.Moderate
