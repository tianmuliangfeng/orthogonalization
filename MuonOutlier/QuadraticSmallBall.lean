import Mathlib.Analysis.Matrix.Normed
import MuonOutlier.QuadraticSmallBallPath
import MuonOutlier.QuadraticSmallBallRotation

/-! The one-sided short-slab bound in the proof of Proposition C.1. -/
namespace MuonOutlier.QuadraticSmallBall
open MeasureTheory ProbabilityTheory QuadraticSign Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section

/-- The paper's numerical bound for the actual diagonal Gaussian quadratic
form. Only the degree-two rotation path is differentiated. -/
theorem diagonal_slab {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∃ i, a i ≠ 0)
    (htrace : ∑ i, a i = 0) :
    0.014 / (1 + 51 * sqrt (∑ i, (a i)^2)) ≤
      (white ι).real {g | halfQuad a g ∈ Ioo 0 1} := by
  classical
  let μ := white ι
  let ρ := μ.prod μ
  let q := halfQuad a
  let T := π/2
  let d := sqrt (∑ i, (a i)^2)
  let δ := μ.real {g | q g ∈ Ioo 0 1}
  let F := fun (p : (ι → ℝ) × (ι → ℝ)) (t : ℝ) => q (rotatePair t p).1
  let O := fun p => volume.real (Icc 0 T ∩ (F p) ⁻¹' Ioo 0 1)
  let R2 := fun p => (diffQuad a p)^2+(mixedQuad a p)^2
  let D := fun p : (ι → ℝ) × (ι → ℝ) => |clip (q p.2)-clip (q p.1)|
  have hqm : Measurable q := by unfold q halfQuad; fun_prop
  have hD (p) : D p ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(clip_mem (q p.1)).1, (clip_mem (q p.1)).2,
      (clip_mem (q p.2)).1, (clip_mem (q p.2)).2]
  have hDi : Integrable D ρ := by
    apply (integrable_const (μ := ρ) (1:ℝ)).mono'
    · unfold D clip q halfQuad
      exact continuous_abs.measurable.comp (by fun_prop) |>.aestronglyMeasurable
    · exact ae_of_all _ (fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hD p)
  have hd2 : d^2 = ∑ i, (a i)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hd : 0 < d := by
    obtain ⟨i,hi⟩ := ha
    exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)
  have hc (x : ι → ℝ) : (∑ i, (a i/2)*((x i)^2-1)) = q x := by
    simp [q, halfQuad, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_div, htrace]
  have hne : ∃ i, a i/2 ≠ 0 := ha.imp (fun _ h => div_ne_zero h (by norm_num))
  have hp := diagonal_positive (fun i => a i/2) hne
  have hn := diagonal_negative (fun i => a i/2) hne
  simp_rw [hc] at hp hn
  have hlower := independent_endpoint_lower μ hqm hp hn
  change 1/60 - δ ≤ ∫ x, ∫ y, D (x,y) ∂μ ∂μ at hlower
  rw [← integral_prod D hDi] at hlower
  have hm : Measurable (Function.uncurry F) := by
    unfold F q halfQuad rotatePair Function.uncurry
    fun_prop
  have hT : 0 ≤ T := div_nonneg pi_pos.le (by norm_num)
  have htime (t : ℝ) : ρ.real {p | F p t ∈ Ioo 0 1} = δ := by
    let S := {x | q x ∈ Ioo 0 1}
    have hs : MeasurableSet S := hqm measurableSet_Ioo
    have hrot := (rotatePair_preserves (ι := ι) t).measure_preimage (measurable_fst hs).nullMeasurableSet
    change (ρ ((rotatePair t) ⁻¹' (Prod.fst ⁻¹' S))).toReal = (μ S).toReal
    rw [hrot, show ((μ.prod μ) (Prod.fst ⁻¹' S)) = μ S by simp [← Set.prod_univ]]
  obtain ⟨hOi,hOe⟩ := mean_occupation ρ hm hT htime
  change Integrable O ρ at hOi
  change (∫ p, O p ∂ρ) = T*δ at hOe
  obtain ⟨hRi,hRe⟩ := speed_second a
  change Integrable R2 ρ at hRi
  change (∫ p, R2 p ∂ρ) = 2 * ∑ i, (a i)^2 at hRe
  have hbound (p) : D p ≤ R2 p / (32*d)^2 + (32*d)*O p := by
    have hR : 0 ≤ R2 p := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hO : 0 ≤ O p := measureReal_nonneg
    by_cases hh : sqrt (R2 p) ≤ 32*d
    · have hL := trig_lipschitz (diffQuad a p) (mixedQuad a p) ((q p.1+q p.2)/2)
      have hfun : F p = fun t => (q p.1+q p.2)/2 +
          (diffQuad a p*cos (2*t)+mixedQuad a p*sin (2*t))/2 :=
        funext (rotate_halfQuad a p)
      rw [← hfun] at hL
      have hP := clipped_path hT hL
      change |clip (F p T)-clip (F p 0)| ≤ ((sqrt (R2 p)).toNNReal:ℝ)*O p at hP
      have hFT : F p T = q p.2 := by simp [F, T, rotatePair]
      have hF0 : F p 0 = q p.1 := by simp [F, rotatePair]
      rw [hFT,hF0,Real.coe_toNNReal _ (sqrt_nonneg _)] at hP
      change |clip (q p.2)-clip (q p.1)| ≤ _
      linarith [mul_le_mul_of_nonneg_right hh hO, div_nonneg hR (sq_nonneg (32*d))]
    · have hbad : (32*d)^2 ≤ R2 p := by nlinarith [Real.sq_sqrt hR, lt_of_not_ge hh]
      have hratio := (le_div_iff₀ (by positivity : 0 < (32*d)^2)).mpr (by simpa using hbad : 1*(32*d)^2 ≤ R2 p)
      linarith [hD p, mul_nonneg (by positivity : 0 ≤ 32*d) hO]
  have hu := integral_mono hDi ((hRi.div_const _).add (hOi.const_mul _)) hbound
  change (∫ p, D p ∂ρ) ≤ ∫ p, R2 p/(32*d)^2+(32*d)*O p ∂ρ at hu
  rw [integral_add (hRi.div_const _) (hOi.const_mul _), integral_div, integral_const_mul,
    hRe,hOe,←hd2, show 2*d^2/(32*d)^2 = 1/512 by field_simp [hd.ne']; ring] at hu
  apply slab_constants hd.le measureReal_nonneg
  change 1/60 - δ ≤ _
  dsimp [T] at hu
  nlinarith [hlower.trans hu]

open scoped Matrix Matrix.Norms.Frobenius

/-- The Frobenius norm of a real symmetric matrix is the Euclidean norm of
its eigenvalue list. Both matrix norms and the trace here are Mathlib's. -/
theorem frobenius_eq_spectrum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) :
    ‖H‖ = sqrt (∑ i, (hH.eigenvalues i)^2) := by
  classical
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hH.eigenvalues
  let E := Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
  have he : H = E D := hH.spectral_theorem
  have h1 : (H*H).trace = ∑ i, (hH.eigenvalues i)^2 := by
    conv_lhs => rw [he, ← map_mul]
    rw [show E (D*D) = (hH.eigenvectorUnitary : Matrix _ _ ℝ) *
        (D*D) * (star hH.eigenvectorUnitary : Matrix _ _ ℝ) from rfl,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]
  have hh (i j : Fin n) : H j i = H i j := by
    simpa using congrFun (congrFun hH.eq i) j
  have h2 : (H*H).trace = ∑ i, ∑ j, (H i j)^2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hh i j, sq]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← h1, h2]
  simp [Real.norm_eq_abs, sq_abs]

/-- The short positive slab bound from C.1 for any nonzero traceless real
symmetric matrix under the standard Gaussian measure. -/
theorem gaussian_positive_slab {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (ht : H.trace = 0) (hne : H ≠ 0) :
    0.014 / (1+51*‖H‖) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {g | dotProduct g.ofLp (H.mulVec g.ofLp)/2 ∈ Ioo 0 1} := by
  classical
  let a := hH.eigenvalues
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! h
    have hz : hH.eigenvalues = 0 := funext h
    exact hne (by rw [hH.spectral_theorem]; simp [hz])
  have htr : ∑ i, a i = 0 := hH.trace_eq_sum_eigenvalues.symm.trans ht
  have he (x : Fin n → ℝ) :
      let g : EuclideanSpace ℝ (Fin n) := ∑ i, x i • hH.eigenvectorBasis i
      dotProduct g.ofLp (H.mulVec g.ofLp)/2 = halfQuad a x := by
    dsimp only
    rw [gaussian_eigenbasis_quadratic H hH x, Finset.sum_div]
    unfold halfQuad
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring
  have hS : MeasurableSet {g : EuclideanSpace ℝ (Fin n) |
      dotProduct g.ofLp (H.mulVec g.ofLp)/2 ∈ Ioo 0 1} := by
    apply MeasurableSet.preimage measurableSet_Ioo
    unfold dotProduct Matrix.mulVec
    fun_prop
  rw [frobenius_eq_spectrum H hH, measureReal_def,
    stdGaussian_eq_map_pi_orthonormalBasis hH.eigenvectorBasis, Measure.map_apply (by fun_prop) hS]
  apply le_trans (diagonal_slab a ha htr) (le_of_eq _)
  congr 2
  ext x
  exact iff_of_eq (congrArg (fun t : ℝ => t ∈ Ioo 0 1) (he x).symm)

end
end MuonOutlier.QuadraticSmallBall

