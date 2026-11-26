import MuonOutlier.SphereGain
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Convex.Function

/-! Finite-width matrix hinge losses in the right singular basis. -/
namespace MuonOutlier.MatrixBlockObjective
open MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators
noncomputable section

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
abbrev Input (ι : Type*) := EuclideanSpace ℝ ι

/-- The action of a rectangular update, represented by its columns. -/
def act (Q : ι → F) (x : Input ι) : F := ∑ i, x i • Q i

@[fun_prop] theorem act_continuous (Q : ι → F) : Continuous (act Q) := by
  unfold act
  fun_prop

/-- Actual hinge for a sample x, with scale 1 on the sphere and 1/√n
on the standard Gaussian before normalization. -/
def hinge (scale r : ℝ) := max (scale*r - 1) 0

/-- The unnormalized singular values a are the singular values of G itself. -/
def rectLoss (μ : Measure (Input ι)) (scale B : ℝ) (a : ι → ℝ) (P Q : ι → F) :=
  B*(∫ x, hinge scale ‖act Q x‖ ∂μ) - ∑ i, a i * inner ℝ (P i) (Q i)

/-- Usual row-by-column action for a square matrix. -/
def squareAct (A : ι → ι → ℝ) (x : Input ι) : Input ι :=
  toLp 2 (fun i => ∑ j, A i j*x j)

@[fun_prop] theorem squareAct_continuous (A : ι → ι → ℝ) : Continuous (squareAct A) := by
  unfold squareAct
  fun_prop

def squareLoss (μ : Measure (Input ι)) (scale B : ℝ) (a : ι → ℝ) (A : ι → ι → ℝ) :=
  B*(∫ x, hinge scale ‖squareAct A x‖ ∂μ) - ∑ i, a i * A i i

def columns (A : ι → ι → ℝ) (j : ι) : Input ι := toLp 2 (fun i => A i j)

theorem squareAct_columns (A : ι → ι → ℝ) (x : Input ι) : squareAct A x = act (columns A) x := by
  ext i
  change ∑ j, A i j*x j = EuclideanSpace.projₗ i (∑ j, x j • columns A j)
  simp [columns,map_sum, mul_comm]

private theorem act_integrable {μ : Measure (Input ι)} (hμ : Integrable id μ) (Q : ι → F) :
    Integrable (act Q) μ := by
  apply integrable_finsetSum
  intro i _
  have hi : Integrable (fun x : Input ι => x i) μ :=
    hμ.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => PiLp.norm_apply_le x i)
  exact hi.smul_const _

theorem rect_hinge_integrable {μ : Measure (Input ι)} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (Q : ι → F) (scale : ℝ) :
    Integrable (fun x => hinge scale ‖act Q x‖) μ :=
  (((act_integrable hμ Q).norm.const_mul scale).sub (integrable_const 1)).sup (integrable_const 0)

theorem square_hinge_integrable {μ : Measure (Input ι)} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (A : ι → ι → ℝ) (scale : ℝ) :
    Integrable (fun x => hinge scale ‖squareAct A x‖) μ := by
  simp_rw [squareAct_columns]
  exact rect_hinge_integrable hμ _ _

/-- Coefficients of the orthogonal output projection in the singular frame. -/
def compress (P Q : ι → F) (i j : ι) := inner ℝ (P i) (Q j)

theorem compress_norm_le (P Q : ι → F) (hP : Orthonormal ℝ P) (x : Input ι) :
    ‖squareAct (compress P Q) x‖ ≤ ‖act Q x‖ := by
  have he (i : ι) : (squareAct (compress P Q) x) i = inner ℝ (P i) (act Q x) := by
    simp [squareAct,compress,act,inner_sum,real_inner_smul_right,mul_comm]
  have h := hP.sum_inner_products_le (s := Finset.univ) (act Q x)
  have hh : ‖squareAct (compress P Q) x‖^2 ≤ ‖act Q x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [he]
    simpa [Real.norm_eq_abs] using h
  nlinarith [norm_nonneg (squareAct (compress P Q) x), norm_nonneg (act Q x)]

theorem compression_loss_le (μ : Measure (Input ι)) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (scale B : ℝ) (hs : 0 ≤ scale) (hB : 0 ≤ B) (a : ι → ℝ) (P Q : ι → F)
    (hP : Orthonormal ℝ P) : squareLoss μ scale B a (compress P Q) ≤ rectLoss μ scale B a P Q := by
  unfold squareLoss rectLoss
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ hB
  apply integral_mono (square_hinge_integrable hμ _ _) (rect_hinge_integrable hμ _ _)
  intro x
  exact max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_left (compress_norm_le P Q hP x) hs) _) le_rfl

private theorem act_combine (A C : ι → ι → ℝ) (u v : ℝ) (x : Input ι) :
    squareAct (u • A + v • C) x = u • squareAct A x + v • squareAct C x := by
  ext i
  change ∑ j, (u*A i j + v*C i j)*x j = u*(∑ j,A i j*x j) + v*(∑ j,C i j*x j)
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- Convexity of the actual square objective at all finite widths. -/
theorem squareLoss_convex (μ : Measure (Input ι)) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (scale B : ℝ) (hs : 0 ≤ scale) (hB : 0 ≤ B) (a : ι → ℝ) :
    ConvexOn ℝ univ (squareLoss μ scale B a) := by
  refine ⟨convex_univ, ?_⟩
  intro A _ C _ u v hu hv huv
  have hpoint (x : Input ι) : hinge scale ‖squareAct (u • A + v • C) x‖ ≤
      u*hinge scale ‖squareAct A x‖ + v*hinge scale ‖squareAct C x‖ := by
    rw [act_combine]
    have ht := norm_add_le (u • squareAct A x) (v • squareAct C x)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv] at ht
    unfold hinge
    apply max_le
    · have ha := le_max_left (scale*‖squareAct A x‖ - 1) 0
      have hc := le_max_left (scale*‖squareAct C x‖ - 1) 0
      nlinarith only [mul_le_mul_of_nonneg_left ht hs, mul_le_mul_of_nonneg_left ha hu,
        mul_le_mul_of_nonneg_left hc hv,huv]
    · exact add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _))
  have hi := integral_mono (square_hinge_integrable hμ _ scale)
    (((square_hinge_integrable hμ A scale).const_mul u).add
      ((square_hinge_integrable hμ C scale).const_mul v)) hpoint
  change (∫ x, _ ∂μ) ≤ ∫ x, u*_ + v*_ ∂μ at hi
  rw [integral_add ((square_hinge_integrable hμ A scale).const_mul u)
    ((square_hinge_integrable hμ C scale).const_mul v), integral_const_mul, integral_const_mul] at hi
  have hlin : (∑ i, a i * ((u • A + v • C) i i)) =
      u*(∑ i,a i*A i i) + v*(∑ i,a i*C i i) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  simp only [squareLoss,smul_eq_mul,hlin]
  linarith only [mul_le_mul_of_nonneg_left hi hB]


/-- Rotation invariance of an ambient input law. -/
def Invariant (μ : Measure (Input ι)) : Prop :=
  ∀ e : Input ι ≃ₗᵢ[ℝ] Input ι, μ.map e = μ

theorem integrate_rotated {μ : Measure (Input ι)} (hrot : Invariant μ)
    (e : Input ι ≃ₗᵢ[ℝ] Input ι) (f : Input ι → ℝ) (hf : Continuous f) :
    (∫ x, f (e x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map e.continuous.measurable.aemeasurable hf.aestronglyMeasurable, hrot]

/-- Canonical spherical law viewed as a law in input coordinates. -/
def ambientSphere (n : ℕ) : Measure (Input (Fin n)) :=
  (SphereGain.uniformSphere n).map (fun z => z.val)

instance ambientSphere_probability {n : ℕ} [NeZero n] : IsProbabilityMeasure (ambientSphere n) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

theorem ambientSphere_integrable {n : ℕ} [NeZero n] : Integrable id (ambientSphere n) := by
  apply (integrable_map_measure aestronglyMeasurable_id measurable_subtype_coe.aemeasurable).mpr
  exact continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ambientSphere_invariant (n : ℕ) : Invariant (ambientSphere n) := by
  intro e
  unfold ambientSphere
  rw [Measure.map_map e.continuous.measurable measurable_subtype_coe]
  have he : Measurable (SphereGain.rotate e) :=
    ((e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  change (SphereGain.uniformSphere n).map (Subtype.val ∘ SphereGain.rotate e) = _
  rw [← Measure.map_map measurable_subtype_coe he, SphereGain.uniformSphere_map_rotate e]

theorem standard_invariant : Invariant (stdGaussian (Input ι)) :=
  fun e => stdGaussian_map e

theorem standard_integrable : Integrable id (stdGaussian (Input ι)) := IsGaussian.integrable_id

/-- A coordinate array can be realized in the output frame by taking
column i equal to dᵢPᵢ. -/
theorem frame_norm_sq (P : ι → F) (hP : Orthonormal ℝ P) (d : ι → ℝ) (x : Input ι) :
    ‖act (fun i => d i • P i) x‖^2 = ∑ i, (x i*d i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [act,smul_smul]
  simpa [sq] using hP.inner_sum (fun i => x i*d i) (fun i => x i*d i) Finset.univ

end
end MuonOutlier.MatrixBlockObjective

