import MuonOutlier.UniformMatrixCap
import MuonOutlier.SampleHullMedian
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Halfspace depth of the centered rank-one Haar projector. -/
namespace MuonOutlier.SampleDepth
open MeasureTheory ProbabilityTheory Set Real SphereGain UniformSlab MatrixTests SampleHull
open GaussianDirection QuadraticSmallBall
open scoped BigOperators Matrix ENNReal
noncomputable section

def proj {n : ℕ} (z : Direction n) := projector (fun i => coord i z)

theorem centered_mass {m : ℕ} (hm : 1≤m) (C : Mat (m+1)) (hC : C.PosDef) (hc : C.trace=1)
    (D : Mat (m+1)) (hD : D.IsSymm) :
    let T := ((m+1:ℕ):ℝ) • C
    sqrt T.det/upper (m+1:ℕ) (operatorNorm T) ≤ (uniformSphere (m+1)).real
      {z | (D*C).trace ≤ dotProduct (fun i => coord i z) (D.mulVec (fun i => coord i z))} := by
  let T := ((m+1:ℕ):ℝ) • C
  let c := (D*C).trace
  let H := D-c • (1:Mat (m+1))
  have ht : T.PosDef := hC.smul (by positivity : 0<((m+1:ℕ):ℝ))
  have htr : T.trace=(m+1:ℕ) := by simp [T,Matrix.trace_smul,hc]
  have hh : H.IsHermitian := by
    simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.IsSymm,H] using
      hD.sub (Matrix.isSymm_one.smul c)
  have hc0 : (H*T).trace=0 := by simp [H,T,sub_mul,Matrix.trace_smul,Matrix.trace_sub,c,hc,smul_eq_mul]
  have h := uniform_gaussian_test hm H T hh ht htr hc0
  rw [Measure.real, ←sphere_halfspace_eq H] at h
  apply h.trans_eq
  unfold Measure.real
  congr 2
  ext z
  have hu : dotProduct (fun i => coord i z) (fun i => coord i z)=1 := by
    simpa [dotProduct,sq] using coord_sq_sum z
  simp only [Set.mem_ofPred_eq,H,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,hu,mul_one,sub_nonneg,c]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
def law {n : ℕ} (enc : Mat n →ₗ[ℝ] E) (C : Mat n) : Measure E :=
  (uniformSphere n).map (fun z => enc (proj z-C))

theorem proj_continuous {n : ℕ} : Continuous (proj (n:=n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (coord_continuous i).mul (coord_continuous j)

omit [FiniteDimensional ℝ E] in
theorem depth_event {n : ℕ} (enc : Mat n →ₗ[ℝ] E) (C : Mat n) (y : E) :
    (law enc C).real {z | inner ℝ y z≤0} = (uniformSphere n).real {z | inner ℝ y (enc (proj z-C))≤0} := by
  have hm : Measurable (fun z => enc (proj z-C)) :=
    (enc.continuous_of_finiteDimensional.comp (proj_continuous.sub continuous_const)).measurable
  rw [law,Measure.real,Measure.map_apply hm (measurableSet_le (by fun_prop) measurable_const)]
  rfl

def fromTuple (n : ℕ) : Coordinates n →ₗ[ℝ] Mat n where
  toFun := fun x => Matrix.of (fun i j => x (i,j))
  map_add' := fun _ _=>rfl
  map_smul' := fun _ _=>rfl

def traceTest {n : ℕ} (D : Mat n) : Mat n →ₗ[ℝ] ℝ where
  toFun := fun X => (D*X).trace
  map_add' := fun _ _=>by simp [mul_add,Matrix.trace_add]
  map_smul' := fun _ _=>by simp [Matrix.trace_smul]

theorem trace_proj {n : ℕ} (D : Mat n) (z : Direction n) :
    (D*proj z).trace=dotProduct (fun i=>coord i z) (D.mulVec (fun i=>coord i z)) := by
  change (∑ i, ∑ j, D i j*(coord j z*coord i z))=∑ i, coord i z*∑ j, D i j*coord j z
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=> by ring

/-- A linear chart and its inverse on the actual centered projectors preserve
all halfspaces. The target-specific determinant and operator norm control
both sides of the depth. -/
theorem determinant_depth {m : ℕ} (hm : 1≤m) (C : Mat (m+1)) (hC : C.PosDef) (hc : C.trace=1)
    (enc : Mat (m+1) →ₗ[ℝ] E) (dec : E →ₗ[ℝ] Mat (m+1))
    (hinv : ∀ z : Direction (m+1), dec (enc (proj z-C))=proj z-C) :
    let T := ((m+1:ℕ):ℝ) • C
    let α := depth (law enc C)
    sqrt T.det / upper (m+1:ℕ) (operatorNorm T) ≤ α ∧ α ≤ sqrt T.det := by
  let α := depth (law enc C)
  let T := ((m+1:ℕ):ℝ) • C
  let d := sqrt T.det
  let U := upper (m+1:ℕ) (operatorNorm T)
  have ht : T.PosDef := hC.smul (by positivity : 0<((m+1:ℕ):ℝ))
  have htr : T.trace=(m+1:ℕ) := by simp [T,Matrix.trace_smul,hc]
  have hd : 0<d := sqrt_pos.mpr ht.det_pos
  have hu : 0<U := lt_of_lt_of_le (by norm_num : (0:ℝ)<60)
    (upper_ge_sixty (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m) : (1:ℝ)≤(m+1:ℕ)) (op_one_of_trace T htr))
  have hs : C.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hlo : d/U ≤ α := by
    apply le_csInf (Set.range_nonempty _)
    rintro p ⟨y,rfl⟩
    change d/U ≤ (law enc C).real {z | inner ℝ y z≤0}
    rw [depth_event]
    let L : Test (m+1) := ((-(innerSL ℝ y).toLinearMap).comp (enc.comp (fromTuple (m+1)))).toContinuousLinearMap
    have hh := centered_mass hm C hC hc (symmetricTest L) (symmetricTest_isSymm L)
    rw [←halfspace_event _ _ _ hs] at hh
    apply hh.trans_eq
    unfold Measure.real
    congr 2
    ext z
    change -inner ℝ y (enc C) ≤ -inner ℝ y (enc (proj z)) ↔ inner ℝ y (enc (proj z-C))≤0
    rw [map_sub,inner_sub_right]
    constructor <;> intro h <;> linarith
  have ha : 0<α := (div_pos hd hu).trans_le hlo
  let p := α.toNNReal
  have hpr : (p:ℝ)=α := Real.coe_toNNReal _ ha.le
  have hp : 0<p := Real.toNNReal_pos.mpr ha
  have htst (D : Mat (m+1)) (hD : D.IsSymm) :
      (p:ℝ≥0∞) ≤ uniformSphere (m+1) {z | (D*C).trace ≤ dotProduct (fun i=>coord i z) (D.mulVec (fun i=>coord i z))} := by
    let L := (-(traceTest D).comp dec).toContinuousLinearMap
    obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℝ E).surjective L
    have hy' (x) : inner ℝ y x = -(D*dec x).trace :=
      congrArg (fun f : StrongDual ℝ E=>f x) hy
    have h := depth_le (law enc C) y
    rw [depth_event] at h
    have he : {z : Direction (m+1) | inner ℝ y (enc (proj z-C))≤0} =
        {z | (D*C).trace ≤ dotProduct (fun i=>coord i z) (D.mulVec (fun i=>coord i z))} := by
      ext z
      simp only [Set.mem_ofPred_eq,hy',hinv,mul_sub,Matrix.trace_sub,trace_proj,neg_nonpos,sub_nonneg]
    rw [he] at h
    have hh := ENNReal.ofReal_le_ofReal h
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    simpa only [p,ENNReal.ofReal,α] using hh
  have hupp := Halfspace.uniform_halfspace_comparison m p hp C hs htst
  have hl := SphereRotation.uniform_posDef_det_lower m C hC
  change ENNReal.ofReal (1/d) ≤ _ at hl
  have hi := ENNReal.toReal_mono (ENNReal.coe_ne_top) (hl.trans hupp)
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.coe_toReal,NNReal.coe_inv,hpr] at hi
  refine ⟨hlo,?_⟩
  rw [one_div,inv_le_inv₀ hd ha] at hi
  exact hi

end
end MuonOutlier.SampleDepth
