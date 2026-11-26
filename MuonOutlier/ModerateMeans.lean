import MuonOutlier.ModerateMatrixLower
import MuonOutlier.MatchedMatrixRadius

/-! First moments of block displacements for finite-width Gaussian and sphere objectives. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real GaussianDirection SpectralBlockLaw
open SpectralSequence MatchedMatrix MatrixBlockObjective BlockSymmetry BlockDual WithLp
open scoped BigOperators
noncomputable section
variable {J : Type*} [Fintype J]

def blockInput {m : ℕ} (L : Layout J (m+1)) (j : J) (g : Space m) (i : Fin (L.size j)) :=
  g (L.index ⟨j,i⟩)

theorem block_input_law {m : ℕ} (L : Layout J (m+1)) (j : J) :
    (stdGaussian (Space m)).map (blockInput L j) = RadialMoments.standardProduct (L.size j) := by
  let T := (toLp 2) ∘ flatten L.index
  have hm := (PiLp.volume_preserving_toLp (Fin (m+1))).measurable
  have hM : Measurable T := hm.comp (flatten_measurable L.index)
  have hr : Measurable (blockInput L j) := by unfold blockInput; fun_prop
  let μ := fun j => RadialMoments.standardProduct (L.size j)
  let (j : J) : IsProbabilityMeasure (μ j) := by unfold μ RadialMoments.standardProduct; infer_instance
  have ht : (Measure.pi μ).map T = stdGaussian (Space m) := by
    rw [← map_pi_eq_stdGaussian, ← flatten_gaussian L.index, Measure.map_map hm (flatten_measurable L.index)]
    rfl
  rw [← ht,Measure.map_map hr hM]
  have he : blockInput L j ∘ T = fun u => u j := by
    ext u i
    exact flatten_apply L.index u j i
  rw [he]
  exact (measurePreserving_eval μ j).map_eq

theorem block_mean {m : ℕ} (L : Layout J (m+1)) (j : J) (hk : 0 < L.size j) :
    let Y := fun g => RadialMoments.gaussianRadius (blockInput L j g)
    Integrable Y (stdGaussian (Space m)) ∧ (∫ g, Y g ∂stdGaussian (Space m)) = meanRadius (L.size j) := by
  let μ := RadialMoments.standardProduct (L.size j)
  let : IsProbabilityMeasure μ := by unfold μ RadialMoments.standardProduct; infer_instance
  have hm : MeasurePreserving (blockInput L j) (stdGaussian (Space m)) μ :=
    ⟨(by unfold blockInput; fun_prop),block_input_law L j⟩
  have hc : Continuous (@RadialMoments.gaussianRadius (L.size j)) := by unfold RadialMoments.gaussianRadius; fun_prop
  have hL : MemLp RadialMoments.gaussianRadius 2 μ :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (Integrable.of_integral_ne_zero
      ((RadialMoments.gaussian_second _ hk).trans_ne one_ne_zero))
  constructor
  · exact hm.integrable_comp_of_integrable (hL.integrable one_le_two)
  · rw [← integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable,hm.map_eq]
    rfl

/-- Cauchy's inequality for the weighted root mean square. -/
theorem weighted_mean_le {p y : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    (∑ j, p j*y j)^2 ≤ ∑ j, p j*(y j)^2 := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => sqrt (p j)) (fun j => sqrt (p j)*y j)
  simp_rw [mul_pow,Real.sq_sqrt (hp _),← mul_assoc,← sq,Real.sq_sqrt (hp _)] at H
  simpa only [hs,one_mul] using H

def blockRMS {m : ℕ} (L : Layout J (m+1)) (y : J → ℝ) := sqrt (energy (fraction L) y)

theorem gaussian_displacement_mean {m : ℕ} (L : Layout J (m+1)) (hk : ∀ j, 0<L.size j)
    (y : J → ℝ) (a : ℝ) (ha : ∀ j, a ≤ meanRadius (L.size j)) :
    blockRMS L y*a ≤ ∫ g, (sqrt (m+1:ℕ))⁻¹*‖squareAct (diagBy (tag L) y) g‖ ∂stdGaussian (Space m) := by
  let μ := stdGaussian (Space m)
  let n := ((m+1:ℕ):ℝ)
  let R := blockRMS L y
  let A := fun g : Space m => (sqrt n)⁻¹*‖squareAct (diagBy (tag L) y) g‖
  let Y := fun j g => RadialMoments.gaussianRadius (blockInput L j g)
  have hn : 0 < n := by dsimp [n];positivity
  have hθ j : 0 < fraction L j := div_pos (Nat.cast_pos.mpr (hk j)) hn
  have hR0 : 0 ≤ R := sqrt_nonneg _
  have hR2 : R^2 = ∑ j, fraction L j * (y j)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun j _ => mul_nonneg (hθ j).le (sq_nonneg _)))
  have hiA : Integrable A μ := by
    have : Integrable (fun g : Space m => ‖squareAct (diagBy (tag L) y) g‖) μ := by
      simp_rw [squareAct_columns, ← ShellMatrix.update_apply]
      exact ((ShellMatrix.update _).integrable_comp (IsGaussian.integrable_id (μ:=μ))).norm
    exact this.const_mul _
  by_cases hR : R=0
  · change R*a ≤ ∫ g, A g ∂μ
    rw [hR,zero_mul]
    exact integral_nonneg (fun _ => mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (norm_nonneg _))
  have hRpos := lt_of_le_of_ne hR0 (Ne.symm hR)
  let p := fun j => fraction L j*(y j)^2/R^2
  have hp j : 0 ≤ p j := div_nonneg (mul_nonneg (hθ j).le (sq_nonneg _)) (sq_nonneg _)
  have hsum : ∑ j, p j = 1 := by dsimp [p];rw [← Finset.sum_div,← hR2,div_self (pow_ne_zero _ hR)]
  have hpt (g : Space m) : R*(∑ j, p j*Y j g) ≤ A g := by
    have H := weighted_mean_le (y:=fun j => Y j g) hp hsum
    have hY j : (Y j g)^2 = blockEnergy L.index g j / (L.size j:ℝ) :=
      RadialMoments.gaussianRadius_sq (blockInput L j g)
    have hA : A g ^2 = (∑ j, blockEnergy L.index g j*(y j)^2)/n := by
      rw [show A g=(sqrt n)⁻¹*‖squareAct (diagBy (tag L) y) g‖ from rfl,mul_pow, inv_pow,Real.sq_sqrt hn.le,
        SpectralMatrixLimit.block_norm_sq,div_eq_inv_mul];rfl
    have hval : R^2 * (∑ j, p j*(Y j g)^2) = A g^2 := by
      rw [hA,Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [hY]
      dsimp [p,fraction]
      change R^2*((L.size j/n*y j^2/R^2)*(blockEnergy L.index g j/(L.size j:ℝ))) = _
      field_simp [hR,hn.ne',(Nat.cast_pos.mpr (hk j) : (0:ℝ)<L.size j).ne']
    have hT := mul_le_mul_of_nonneg_left H (sq_nonneg R)
    rw [hval,←mul_pow] at hT
    have hA0 : 0 ≤ A g := mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (norm_nonneg _)
    nlinarith
  have hm (j) := block_mean L j (hk j)
  have hi j : Integrable (fun g => p j*Y j g) μ := (hm j).1.const_mul _
  have hl := integral_mono ((integrable_finsetSum _ (fun j _ => hi j)).const_mul R) hiA hpt
  change (∫ g, R*(∑ j, p j*Y j g) ∂μ) ≤ _ at hl
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)] at hl
  simp_rw [integral_const_mul, show ∀ j, (∫ g, Y j g ∂μ) = meanRadius (L.size j) from fun j => (hm j).2] at hl
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (ha j) (hp j))
  rw [← Finset.sum_mul,hsum,one_mul] at h
  exact (mul_le_mul_of_nonneg_left h hRpos.le).trans hl

end
end MuonOutlier.Moderate
