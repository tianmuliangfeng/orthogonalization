import MuonOutlier.SphereGain
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Second and fourth moments of squared coordinates of the uniform sphere. -/
namespace MuonOutlier.DeterminantUpper
open MeasureTheory SphereGain
open scoped BigOperators
noncomputable section

variable {n : ℕ}

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private def axis (i : Fin n) : V n := EuclideanSpace.single i 1
private def fourth (v : V n) :=
  ∫ z : Direction n, (inner ℝ v z.val)^4 ∂uniformSphere n

private theorem axis_norm (i : Fin n) : ‖axis i‖ = 1 := by simp [axis]
private theorem axis_inner (i : Fin n) (v : V n) : inner ℝ (axis i) v = v i := by
  simp [axis, EuclideanSpace.inner_single_left]

variable [NeZero n]

private theorem sphere_int {f : Direction n → ℝ} (h : Continuous f) :
    Integrable f (uniformSphere n) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Rotation and homogeneity determine the fourth moment in any direction
from the fourth moment of one coordinate. -/
private theorem fourth_formula (v : V n) :
    fourth v = ‖v‖^4 * fourth (axis (0 : Fin n)) := by
  let e := (ℝ ∙ (v - ‖v‖ • axis (0 : Fin n)))ᗮ.reflection
  have he : e v = ‖v‖ • axis (0 : Fin n) :=
    Submodule.reflection_sub (by simp [norm_smul, axis_norm])
  have hint := uniformSphere_rotationInvariant e
    (fun z : Direction n => (inner ℝ (e v) z.val)^4) (by fun_prop)
  change (∫ z : Direction n, (inner ℝ (e v) (e z.val))^4 ∂uniformSphere n) = _ at hint
  simp only [e.inner_map_map] at hint
  simp only [he, real_inner_smul_left, mul_pow, integral_const_mul] at hint
  exact hint

private theorem fourth_axis (i : Fin n) :
    (∫ z, (coord i z)^4 ∂uniformSphere n) = fourth (axis (0 : Fin n)) := by
  simpa [fourth, axis_norm, axis_inner, coord] using fourth_formula (axis i)

private theorem mixed_fourth (i j : Fin n) (hij : i ≠ j) :
    (∫ z, (coord i z)^2 * (coord j z)^2 ∂uniformSphere n) =
      fourth (axis (0 : Fin n))/3 := by
  let c := fourth (axis (0 : Fin n))
  have hab : inner ℝ (axis i) (axis j) = 0 := by
    rw [axis_inner]
    simp [axis, hij]
  have hv : ‖axis i + axis j‖ ^ 2 = 2 := by norm_num [norm_add_sq_real, axis_norm, hab]
  have hw : ‖axis i - axis j‖ ^ 2 = 2 := by norm_num [norm_sub_sq_real, axis_norm, hab]
  have hplus : (∫ z, (coord i z + coord j z)^4 ∂uniformSphere n) = 4*c := by
    have h := fourth_formula (axis i + axis j)
    rw [show ‖axis i + axis j‖^4 = 4 by nlinarith [sq (‖axis i + axis j‖^2)]] at h
    simpa [fourth, inner_add_left, axis_inner, coord, c] using h
  have hminus : (∫ z, (coord i z - coord j z)^4 ∂uniformSphere n) = 4*c := by
    have h := fourth_formula (axis i - axis j)
    rw [show ‖axis i - axis j‖^4 = 4 by nlinarith [sq (‖axis i - axis j‖^2)]] at h
    simpa [fourth, inner_sub_left, axis_inner, coord, c] using h
  have hp (z : Direction n) :
      (coord i z+coord j z)^4 + (coord i z-coord j z)^4 =
      2*(coord i z)^4 + 2*(coord j z)^4 + 12*((coord i z)^2*(coord j z)^2) := by ring
  have hi := congrArg (fun f : Direction n → ℝ => ∫ z, f z ∂uniformSphere n) (funext hp)
  change (∫ z, _ + _ ∂uniformSphere n) = (∫ z, _ + _ ∂uniformSphere n) at hi
  rw [integral_add (sphere_int (by fun_prop)) (sphere_int (by fun_prop)),
    integral_add (sphere_int (by fun_prop)) (sphere_int (by fun_prop)),
    integral_add (sphere_int (by fun_prop)) (sphere_int (by fun_prop)),
    hplus, hminus] at hi
  simp only [integral_const_mul, fourth_axis] at hi
  dsimp only [c] at hi
  linarith

/-- The squared-coordinate moment, including the diagonal value 3/[n(n+2)]
and the distinct-coordinate value 1/[n(n+2)]. -/
theorem sphere_squared_coordinate_moment (i j : Fin n) :
    (∫ z, (coord i z)^2 * (coord j z)^2 ∂uniformSphere n) =
      (if i = j then (3:ℝ) else 1) / ((n:ℝ)*(n+2)) := by
  classical
  let c := fourth (axis (0 : Fin n))
  have hex k : (∫ z, (coord i z)^2 * (coord k z)^2 ∂uniformSphere n) =
      c/3 + (if k = i then 2*c/3 else 0) := by
    by_cases h : k=i
    · subst k
      simp only [ite_true, eq_self]
      have hpow (z : Direction n) : (coord i z)^2 * (coord i z)^2 = (coord i z)^4 := by ring
      simp_rw [hpow]
      rw [fourth_axis]
      dsimp only [c]
      ring
    · simp [h, mixed_fourth i k (Ne.symm h), c]
  have htotal (z : Direction n) : ∑ k, (coord i z)^2*(coord k z)^2 = (coord i z)^2 := by
    rw [← Finset.mul_sum, coord_sq_sum, mul_one]
  have hsecond : (∫ z, (coord i z)^2 ∂uniformSphere n) = (n:ℝ)⁻¹ := by
    simpa [sq] using isotropic_of_rotationInvariant _ uniformSphere_rotationInvariant i i
  have h := congrArg (fun f : Direction n → ℝ => ∫ z, f z ∂uniformSphere n) (funext htotal)
  change (∫ z, ∑ k, _ ∂uniformSphere n) = (∫ z, (coord i z)^2 ∂uniformSphere n) at h
  rw [integral_finsetSum _ (fun k _ => sphere_int (by fun_prop)), hsecond] at h
  simp_rw [hex, Finset.sum_add_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hc : c = 3 / ((n:ℝ)*(n+2)) := by
    rw [eq_div_iff (by positivity)]
    field_simp [hn.ne'] at h
    linarith
  rw [hex, hc]
  by_cases h : i=j
  · subst j; simp; ring
  · simp [h, Ne.symm h]
    field_simp

/-- Diagonal quadratic form on the unit sphere. -/
def quad (t : Fin n → ℝ) (z : Direction n) : ℝ := ∑ i, t i * (coord i z)^2

omit [NeZero n] in
theorem quad_continuous (t : Fin n → ℝ) : Continuous (quad t) := by unfold quad; fun_prop

/-- Exact second moment after centering the spectrum so its entries sum to zero. -/
theorem centered_quad_second (b : Fin n → ℝ) (hb : ∑ i, b i = 0) :
    (∫ z, (quad b z)^2 ∂uniformSphere n) =
      2*(∑ i, (b i)^2)/((n:ℝ)*(n+2)) := by
  classical
  let N := (n:ℝ)*(n+2)
  have expand (z : Direction n) : (quad b z)^2 =
      ∑ i, ∑ j, (b i * b j) * ((coord i z)^2 * (coord j z)^2) := by
    simp only [quad, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => sphere_int (by fun_prop))]
  have hi i j : Integrable (fun z : Direction n => (b i*b j)*((coord i z)^2*(coord j z)^2)) (uniformSphere n) :=
    sphere_int (by fun_prop)
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul,
    sphere_squared_coordinate_moment]
  have row (i : Fin n) : (∑ j, (b i*b j)*((if i=j then (3:ℝ) else 1) / N)) =
      (2*(b i)^2)/N := by
    have hterm (j : Fin n) : (b i*b j)*((if i=j then (3:ℝ) else 1)/N) =
        ((b i/N) * b j) + (if j=i then 2*(b i)^2/N else 0) := by
      by_cases he : i=j
      · subst j; simp; ring
      · simp [he, Ne.symm he]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb]
    simp
  change (∑ i, ∑ j, _ * ((if i=j then (3:ℝ) else 1)/N)) = _
  simp_rw [row, ← Finset.sum_div, ← Finset.mul_sum]
  rfl

/-- The integral of q−1 squared for trace-normalized diagonal T. -/
theorem quad_deviation (t : Fin n → ℝ) (ht : ∑ i, t i = n) :
    (∫ z, (quad t z - 1)^2 ∂uniformSphere n) =
      2*(∑ i, (t i-1)^2)/((n:ℝ)*(n+2)) := by
  have hb : ∑ i, (t i-1) = 0 := by simp [Finset.sum_sub_distrib,ht]
  have hcenter (z : Direction n) : quad t z - 1 = quad (fun i => t i-1) z := by
    simp [quad, sub_mul, Finset.sum_sub_distrib, coord_sq_sum]
  simp_rw [hcenter, centered_quad_second _ hb]

/-- The width of the one-sided Chebyshev event, in singular coordinates. -/
def allowance (t : Fin n → ℝ) : ℝ :=
  Real.sqrt 240 * Real.sqrt (∑ i, (t i-1)^2) / Real.sqrt ((n:ℝ)*(n+2))

omit [NeZero n] in
theorem allowance_nonneg (t : Fin n → ℝ) : 0 ≤ allowance t := by unfold allowance; positivity

/-- On the canonical Haar sphere q exceeds 1+d with probability at most 1/120,
including the zero-dispersion case. -/
theorem quad_large_mass (t : Fin n → ℝ) (ht : ∑ i, t i = n) :
    uniformSphere n {z | 1+allowance t < quad t z} ≤ ENNReal.ofReal (1/120) := by
  let d := allowance t
  let N := (n:ℝ)*(n+2)
  let S := ∑ i, (t i-1)^2
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hN : 0 < N := by unfold N; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : d^2 = 240*S/N := by
    change (Real.sqrt 240 * Real.sqrt S / Real.sqrt N)^2 = _
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hS,Real.sq_sqrt hN.le]
  by_cases hp : 0 < d
  · have hmark := mul_meas_ge_le_integral_of_nonneg (μ := uniformSphere n)
      (f := fun z => (quad t z-1)^2) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (sphere_int (((quad_continuous _).sub continuous_const).pow _)) (d^2)
    rw [quad_deviation t ht] at hmark
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    change (uniformSphere n).real _ ≤ _
    have hm : (uniformSphere n).real {z | 1+d < quad t z} ≤
        (uniformSphere n).real {z | d^2 ≤ (quad t z-1)^2} :=
      measureReal_mono (fun z hz => by
        change 1+d < quad t z at hz
        change d^2 ≤ (quad t z-1)^2
        exact pow_le_pow_left₀ hp.le (by linarith) _)
    apply hm.trans
    have hh : 2*S/N = d^2/120 := by rw [hsq]; ring
    change d^2 * _ ≤ 2*S/N at hmark
    rw [hh] at hmark
    nlinarith [sq_pos_of_pos hp]
  · have hd : d = 0 := le_antisymm (le_of_not_gt hp) (allowance_nonneg t)
    have hS0 : S = 0 := by rw [hd] at hsq; field_simp [hN.ne'] at hsq; linarith
    have he i : t i=1 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun i => (t i-1)^2) (fun _ _ => sq_nonneg _)).mp hS0 i (Finset.mem_univ _)
      nlinarith
    have hevent : {z | 1+allowance t < quad t z} = ∅ := by
      change {z | 1+d < quad t z} = ∅
      ext z
      simp [hd, quad, he, coord_sq_sum]
    simp [hevent]



end
end MuonOutlier.DeterminantUpper
