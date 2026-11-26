import MuonOutlier.RankDerivative
import MuonOutlier.RankCoordinates
/-! The full expected matrix derivative on the compact polar ray. -/
namespace MuonOutlier.RankCoordinates
open MeasureTheory ProbabilityTheory Real Set SphereGain ShellMatrix RankDerivative RankDeficient BetaMatrix
open scoped BigOperators Topology
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "U" => Update n F

def gradient (A : Finset (Fin n)) (p : Fin n → F) (σ : Fin n → ℝ) : U →L[ℝ] ℝ :=
  ∑ i∈A, σ i • (innerSL ℝ (p i)).comp (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i 1))

theorem gradient_apply (A : Finset (Fin n)) (p : Fin n → F) (σ : Fin n → ℝ) (D : U) :
    gradient A p σ D = ∑ i∈A, σ i * inner ℝ (p i) (cols D i) := by simp [gradient,cols]

theorem columns_apply (D : U) (z : Direction n) :
    D z.val = ∑ j, coord j z • cols D j := by
  calc _ = update (cols D) z.val := by rw [update_cols]
       _ = _ := update_apply _ _

theorem point_sum (A : Finset (Fin n)) (p : Fin n → F) (hp : Orthonormal ℝ (fun i : A => p i.val))
    {c t : ℝ} (ht : 0<t) (z : Direction n) (D : U) :
    sample c (t • compactMap A p) z D =
      ∑ i∈A, ∑ j, (weight A (factor c t) z * coord i z * coord j z) * inner ℝ (p i) (cols D j) := by
  rw [sample_apply]
  have he : ‖(t • compactMap A p) z.val‖ = t*sqrt (energy A z) := by
    simp only [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ht,partial_norm A p hp]
  rw [he]
  have hk : (if c<t*sqrt (energy A z) then (t*sqrt (energy A z))⁻¹*inner ℝ ((t • compactMap A p) z.val) (D z.val) else 0) =
      weight A (factor c t) z * inner ℝ (compactMap A p z.val) (D z.val) := by
    unfold weight factor;dsimp only [Function.comp_apply]
    split_ifs <;> simp [real_inner_smul_left,ht.ne',mul_left_comm,mul_comm,mul_assoc]
  rw [hk,partial_apply,columns_apply, sum_inner]
  simp only [real_inner_smul_left,inner_sum,real_inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

private theorem sum_diag [NeZero n] (A : Finset (Fin n)) {c t : ℝ} (hc : 0<c) (ht : 0<t)
    (p : Fin n → F) (D : U) {i : Fin n} (hi : i∈A) :
    ∑ j, entry A (factor c t) i j * inner ℝ (p i) (cols D j) =
      ((∫ z, if c<t*sqrt (energy A z) then sqrt (energy A z) else 0 ∂uniformSphere n)/A.card) *
        inner ℝ (p i) (cols D i) := by
  rw [Finset.sum_eq_single i]
  · rw [active_entry A hc ht hi]
  · intro j _ hj;simp [off_diagonal A (factor_measurable c t) hj.symm]
  · simp

variable [FiniteDimensional ℝ F]
theorem gradient_formula [NeZero n] (A : Finset (Fin n)) (p : Fin n → F)
    (hp : Orthonormal ℝ (fun i : A => p i.val)) {a b c t : ℝ} (hc : 0<c) (ht : 0<t)
    (H : (uniformSphere n).map (energy A)=betaMeasure a b) :
    (∫ z, sample c (t • compactMap A p) z ∂uniformSphere n) =
       (RankRay.rayMoment a b c t/A.card) • gradient A p (fun _ => 1) := by
  have hk := no_kink H p hp hc ht
  have hi := (hinge_derivative hc _ hk).1
  ext D
  rw [ContinuousLinearMap.integral_apply hi,smul_apply,smul_eq_mul,gradient_apply]
  simp only [one_mul,Finset.mul_sum]
  have h : ∀ i j : Fin n, Integrable (fun z => (weight A (factor c t) z * coord i z * coord j z) *
      inner ℝ (p i) (cols D j)) (uniformSphere n) := fun i j => (entries_integrable A hc ht i j).mul_const _
  simp_rw [point_sum A p hp ht]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  apply Finset.sum_congr rfl
  intro i hiA
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp_rw [integral_mul_const]
  rw [show (∑ j, (∫ z, weight A (factor c t) z*coord i z*coord j z ∂uniformSphere n)*inner ℝ (p i) (cols D j)) =
       _ from sum_diag A hc ht p D hiA]
  have hf : Measurable (fun u : ℝ => if c<t*sqrt u then sqrt u else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) continuous_sqrt.measurable measurable_const
  rw [RankRay.rayMoment,← H,integral_map (energy_continuous A).measurable.aemeasurable hf.aestronglyMeasurable]

end
end MuonOutlier.RankCoordinates
