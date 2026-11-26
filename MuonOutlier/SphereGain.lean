import MuonOutlier.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite-width hinge gains in right-singular-vector coordinates (Section 3.1).
The input measure is on the actual Euclidean unit sphere. The coordinate
second-moment formula is an explicit premise, shared by all isotropic
spherical laws. The output can have any dimension, and the columns of a
competing update are arbitrary. -/

namespace MuonOutlier.SphereGain

open MeasureTheory
open scoped BigOperators Pointwise

noncomputable section

abbrev Direction (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

def coord {n : ℕ} (i : Fin n) (z : Direction n) : ℝ := z.val i

@[fun_prop] theorem coord_continuous {n : ℕ} (i : Fin n) :
    Continuous (coord i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtype_val

theorem coord_sq_sum {n : ℕ} (z : Direction n) : ∑ i, coord i z ^ 2 = 1 := by
  have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  simp [coord, ← EuclideanSpace.real_norm_sq_eq, hz]

/-- Trace normalization uses the input width. -/
def Isotropic {n : ℕ} (μ : Measure (Direction n)) : Prop :=
  ∀ i j : Fin n, (∫ z, coord i z * coord j z ∂μ) =
    if i = j then (n : ℝ)⁻¹ else 0

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Applying a rectangular matrix given by its columns in the input basis. -/
def action (Q : Fin n → F) (z : Direction n) : F := ∑ i, coord i z • Q i

@[fun_prop] theorem action_continuous (Q : Fin n → F) : Continuous (action Q) := by
  unfold action
  fun_prop

/-- D contains the columns of the normalized gradient nG; Q is the update. -/
def gain (μ : Measure (Direction n)) (B : ℝ) (D Q : Fin n → F) : ℝ :=
  (∑ i, inner ℝ (D i) (Q i)) / n - B * ∫ z, max (‖action Q z‖ - 1) 0 ∂μ

private theorem integrable_cont {μ : Measure (Direction n)} [IsProbabilityMeasure μ]
    {f : Direction n → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

abbrev Ortho (n : ℕ) := EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)

/-- The action on the sphere of an ambient orthogonal change of coordinates. -/
def rotate (e : Ortho n) (z : Direction n) : Direction n :=
  ⟨e z.val, mem_sphere_zero_iff_norm.mpr ((e.norm_map z.val).trans
    (mem_sphere_zero_iff_norm.mp z.property))⟩

/-- Invariance in law, tested against continuous real functions. -/
def RotationInvariant (μ : Measure (Direction n)) : Prop :=
  ∀ (e : Ortho n) (f : Direction n → ℝ), Continuous f →
    (∫ z, f (rotate e z) ∂μ) = ∫ z, f z ∂μ

/-- Orthogonal symmetry forces the matrix of second moments to be I/n.
A sign change kills cross terms. Swapping two coordinates equates the
diagonal terms; summing them uses the exact sphere equation. -/
theorem isotropic_of_rotationInvariant (μ : Measure (Direction n)) [IsProbabilityMeasure μ]
    (hμ : RotationInvariant μ) : Isotropic μ := by
  intro i j
  classical
  by_cases h : i = j
  · subst j
    simp only [ite_true, eq_self]
    have equal (k : Fin n) :
        (∫ z, coord k z * coord k z ∂μ) = ∫ z, coord i z * coord i z ∂μ := by
      let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
      have hswap (z : Direction n) : coord i (rotate e z) = coord k z := by
        change z.val ((Equiv.swap i k).symm i) = z.val k
        simp
      simpa only [hswap] using hμ e (fun z => coord i z * coord i z) (by fun_prop)
    have hsum : (∫ z, ∑ k, coord k z * coord k z ∂μ) = 1 := by
      simp [← sq, coord_sq_sum]
    rw [integral_finsetSum _ (fun k _ => integrable_cont (by fun_prop))] at hsum
    simp only [equal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    rw [inv_eq_one_div, eq_div_iff hn, mul_comm]
    exact hsum
  · simp only [h, ite_false]
    let flip (k : Fin n) : ℝ ≃ₗᵢ[ℝ] ℝ :=
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
    let e : Ortho n := LinearIsometryEquiv.piLpCongrRight 2 flip
    have hi (z : Direction n) : coord i (rotate e z) = -coord i z := by
      change flip i (coord i z) = _
      simp [flip]
    have hj (z : Direction n) : coord j (rotate e z) = coord j z := by
      change flip j (coord j z) = _
      simp [flip, Ne.symm h]
    have H := hμ e (fun z => coord i z * coord j z) (by fun_prop)
    simp only [hi, hj, neg_mul, integral_neg] at H
    linarith

/-- Haar surface measure obtained by assigning to a patch the volume of
its unit radial cone times the ambient dimension. -/
def surface (n : ℕ) : Measure (Direction n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Normalized Euclidean surface measure. -/
def uniformSphere (n : ℕ) : Measure (Direction n) :=
  ((surface n) Set.univ)⁻¹ • surface n

instance uniformSphere_probability [NeZero n] : IsProbabilityMeasure (uniformSphere n) where
  measure_univ := by
    have h : surface n ≠ 0 := Measure.toSphere_ne_zero _
    have hfin : IsFiniteMeasure (surface n) := by unfold surface; infer_instance
    change ((surface n) Set.univ)⁻¹ * ((surface n) Set.univ) = 1
    exact ENNReal.inv_mul_cancel (fun h0 => h (Measure.measure_univ_eq_zero.mp h0))
      (measure_ne_top _ _)

/-- Rotating a radial cone is the same as taking the cone of its rotated
surface patch. Ambient volume is preserved by linear isometries. -/
theorem uniformSphere_map_rotate (e : Ortho n) :
    Measure.map (rotate e) (uniformSphere n) = uniformSphere n := by
  have he : Continuous (rotate e) :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hcone (s : Set (Direction n)) :
      Set.Ioo (0:ℝ) 1 • (Subtype.val '' (rotate e ⁻¹' s)) =
      e ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨rotate e z, hz, rfl⟩, (e.map_smul _ _).symm⟩
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨rotate e.symm z, ?_, rfl⟩, ?_⟩
      · have hrot : rotate e (rotate e.symm z) = z := Subtype.ext (e.apply_symm_apply z.val)
        change rotate e (rotate e.symm z) ∈ s
        rwa [hrot]
      · apply e.injective
        simpa [rotate] using h
  have hmap : Measure.map (rotate e) (surface n) = surface n := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply he.measurable hs]
    unfold surface
    rw [Measure.toSphere_apply' _ (he.measurable hs), Measure.toSphere_apply' _ hs, hcone]
    congr 1
    exact (e.toHomeomorph.measurableEmbedding.map_apply volume _).symm.trans
      (congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) => ν _) e.measurePreserving.map_eq)
  simp [uniformSphere, Measure.map_smul _ he.measurable.aemeasurable, hmap]

theorem uniformSphere_rotationInvariant : RotationInvariant (uniformSphere n) := by
  intro e f hf
  have he : Continuous (rotate e) :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  rw [← integral_map he.measurable.aemeasurable hf.aestronglyMeasurable, uniformSphere_map_rotate]

/-- Expanding both images in the column basis reduces the mean pairing
to the Kronecker delta in the second moments. -/
theorem mean_inner_action (μ : Measure (Direction n)) [IsProbabilityMeasure μ]
    (hμ : Isotropic μ) (D Q : Fin n → F) :
    (∫ z, inner ℝ (action D z) (action Q z) ∂μ) = (∑ i, inner ℝ (D i) (Q i)) / n := by
  classical
  have expand (z : Direction n) : inner ℝ (action D z) (action Q z) =
      ∑ i, ∑ j, coord i z * coord j z * inner ℝ (D i) (Q j) := by
    unfold action
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_right, real_inner_smul_left]
    simp [mul_assoc, mul_comm]
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => integrable_cont (by fun_prop))]
  rw [div_eq_inv_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => integrable_cont (by fun_prop))]
  have moment (j : Fin n) :
      (∫ z, coord i z * coord j z * inner ℝ (D i) (Q j) ∂μ) =
      (if i = j then (n : ℝ)⁻¹ else 0) * inner ℝ (D i) (Q j) := by
    rw [integral_mul_const, hμ i j]
  simp [moment, ite_mul]

/-- Pointwise cap. This scalar inequality holds for every radius. -/
theorem capped_hinge {A B r : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    A * r - B * max (r-1) 0 ≤ A := by
  by_cases h : r ≤ 1
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonneg hA (sub_nonneg.mpr h)]
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (show 0 ≤ r-1 by linarith)]

/-- Matrix-level upper bound with a pointwise bound on the normalized
gradient image of each unit input. -/
theorem gain_le_of_image_bound (μ : Measure (Direction n)) [IsProbabilityMeasure μ]
    (hμ : Isotropic μ) (D Q : Fin n → F) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hD : ∀ z, ‖action D z‖ ≤ A) : gain μ B D Q ≤ A := by
  unfold gain
  rw [← mean_inner_action μ hμ, ← integral_const_mul, ← integral_sub
    (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop))]
  have hpoint (z : Direction n) :
      inner ℝ (action D z) (action Q z) - B * max (‖action Q z‖ - 1) 0 ≤ A := by
    have hp := (real_inner_le_norm (action D z) (action Q z)).trans
      (mul_le_mul_of_nonneg_right (hD z) (norm_nonneg (action Q z)))
    linarith [capped_hinge (r := ‖action Q z‖) hA hAB]
  simpa using (integral_mono (μ := μ) (integrable_cont (by fun_prop))
    (integrable_const A) hpoint)

/-- Parseval for the normalized gradient columns in singular-vector coordinates. -/
theorem frame_action_sq (u : Fin n → F) (hu : Orthonormal ℝ u) (a : Fin n → ℝ)
    (z : Direction n) : ‖action (fun i => a i • u i) z‖ ^ 2 =
      ∑ i, (coord i z * a i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [action, smul_smul]
  simpa [sq] using hu.inner_sum (fun i => coord i z * a i)
    (fun i => coord i z * a i) Finset.univ

theorem frame_action_norm (u : Fin n → F) (hu : Orthonormal ℝ u) (z : Direction n) :
    ‖action u z‖ = 1 := by
  have h := frame_action_sq u hu (fun _ => 1) z
  simp only [one_smul, mul_one, coord_sq_sum] at h
  nlinarith [norm_nonneg (action u z)]

theorem frame_image_bound (u : Fin n → F) (hu : Orthonormal ℝ u) (a : Fin n → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ A) (z : Direction n) :
    ‖action (fun i => a i • u i) z‖ ≤ A := by
  have hsq : ‖action (fun i => a i • u i) z‖^2 ≤ A^2 := calc
    _ = _ := frame_action_sq u hu a z
    _ ≤ ∑ i, (coord i z)^2 * A^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow]
      have hprod := mul_nonneg (sub_nonneg.mpr (ha i).2) (add_nonneg hA (ha i).1)
      exact mul_le_mul_of_nonneg_left (show a i ^ 2 ≤ A ^ 2 by nlinarith) (sq_nonneg _)
    _ = A^2 := by rw [← Finset.sum_mul, coord_sq_sum, one_mul]
  nlinarith [norm_nonneg (action (fun i => a i • u i) z)]

/-- Any competing matrix lies between the attainable unit polar gain (for the
supremum) and the largest normalized singular value (for every update). -/
theorem normalized_frame_gain_bounds (μ : Measure (Direction n)) [IsProbabilityMeasure μ]
    (hμ : Isotropic μ) (hn : 0 < n) (u : Fin n → F) (hu : Orthonormal ℝ u)
    (a : Fin n → ℝ) (hs : ∑ i, a i = (n : ℝ)) {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ A) :
    let gains := Set.range (gain μ B (fun i => a i • u i))
    1 ∈ gains ∧ BddAbove gains ∧ 1 ≤ sSup gains ∧ sSup gains ≤ A := by
  dsimp only
  let gains := Set.range (gain μ B (fun i => a i • u i))
  have attainable : (1 : ℝ) ∈ gains := by
    refine ⟨u, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [gain, frame_action_norm u hu, real_inner_smul_left,
      hu.norm_eq_one, hs, hn']
  have cap : ∀ y ∈ gains, y ≤ A := by
    rintro y ⟨Q, rfl⟩
    exact gain_le_of_image_bound μ hμ _ Q hA hAB (frame_image_bound u hu a hA ha)
  have hb : BddAbove gains := ⟨A, cap⟩
  exact ⟨attainable, hb, le_csSup hb attainable, csSup_le ⟨1, attainable⟩ cap⟩

/-- Finite outlier gain. All rectangular updates compete; no a priori bound on
their norm or on their gain is imposed. The estimate is valid for all slopes
at least as large as the bulk normalized singular value. -/
theorem outlier_finite_gain (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (μ : Measure (Direction (m+1))) [IsProbabilityMeasure μ] (hμ : Isotropic μ)
    (u : Fin (m+1) → F) (hu : Orthonormal ℝ u) (B : ℝ)
    (hB : Spectrum.bulk m x ≤ B) :
    let gains := Set.range (gain μ B (fun i => Spectrum.values m x i • u i))
    BddAbove gains ∧ 0 ≤ sSup gains - 1 ∧ sSup gains - 1 ≤ (1-x)/m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have heq : Spectrum.bulk m x = 1 + (1-x)/m := by
    unfold Spectrum.bulk
    field_simp
    ring
  have hbulk : 1 ≤ Spectrum.bulk m x := by
    rw [heq]
    linarith [div_nonneg (sub_nonneg.mpr hx1) hm'.le]
  have hvals i : 0 ≤ Spectrum.values m x i ∧ Spectrum.values m x i ≤ Spectrum.bulk m x := by
    refine ⟨(Spectrum.values_pos m hm x hx hx1 i).le, ?_⟩
    unfold Spectrum.values
    split
    · exact hx1.trans hbulk
    · exact le_rfl
  have h := normalized_frame_gain_bounds μ hμ (Nat.succ_pos _) u hu (Spectrum.values m x)
      (by simpa using Spectrum.sum_values m hm x) (by linarith : 0 ≤ Spectrum.bulk m x) hB hvals
  dsimp only at h ⊢
  exact ⟨h.2.1, sub_nonneg.mpr h.2.2.1, by linarith [h.2.2.2]⟩

/-- Restriction of the matrix gain to the nonnegative polar ray, for any
probability on the sphere. Every sampled output displacement has length t. -/
theorem polar_ray_gain (μ : Measure (Direction n)) [IsProbabilityMeasure μ]
    (hn : 0 < n) (u : Fin n → F) (hu : Orthonormal ℝ u)
    (a : Fin n → ℝ) (hs : ∑ i, a i = (n : ℝ)) (B t : ℝ) (ht : 0 ≤ t) :
    gain μ B (fun i => a i • u i) (fun i => t • u i) = t - B * max (t-1) 0 := by
  have hscale (z : Direction n) : action (fun i => t • u i) z = t • action u z := by
    simp [action, Finset.smul_sum, smul_smul, mul_comm]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [gain, hscale, norm_smul, frame_action_norm u hu, Real.norm_eq_abs, abs_of_nonneg ht,
    real_inner_smul_left, real_inner_smul_right, hu.norm_eq_one, ← Finset.mul_sum, hs, hn']

/-- The polar-ray supremum is attained at one for every slope at least one. -/
theorem polar_gain_eq_one (μ : Measure (Direction n)) [IsProbabilityMeasure μ]
    (hn : 0 < n) (u : Fin n → F) (hu : Orthonormal ℝ u)
    (a : Fin n → ℝ) (hs : ∑ i, a i = (n : ℝ)) (B : ℝ) (hB : 1 ≤ B) :
    sSup (Set.range (fun t : Set.Ici (0:ℝ) =>
      gain μ B (fun i => a i • u i) (fun i => (t : ℝ) • u i))) = 1 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨⟨1, Set.mem_Ici.mpr (show (0 : ℝ) ≤ 1 by norm_num)⟩, ?_⟩
    change gain μ B (fun i => a i • u i) (fun i => (1 : ℝ) • u i) = 1
    rw [polar_ray_gain μ hn u hu a hs B 1 zero_le_one]
    simp
  · rintro y ⟨t, rfl⟩
    change gain μ B (fun i => a i • u i) (fun i => (t : ℝ) • u i) ≤ 1
    rw [polar_ray_gain μ hn u hu a hs B t t.property]
    simpa using capped_hinge (r := (t : ℝ)) zero_le_one hB

/-- The finite-width gap for the manuscript's exact exceptional spectrum,
uniform spherical distribution and prescribed evaluation slope B=n.
The gradient is expressed in its right singular basis; all competing
updates are arbitrary columns in that same basis. -/
theorem uniform_outlier_gap (m : ℕ) (hm : 0 < m) (γ : ℝ) (hγ : 0 < γ)
    (u : Fin (m+1) → F) (hu : Orthonormal ℝ u) :
    let n := m + 1
    let x := Real.exp (-γ * (n : ℝ))
    let D := fun i => Spectrum.values m x i • u i
    let L := gain (uniformSphere n) n D
    let free := sSup (Set.range L)
    let polar := sSup (Set.range (fun t : Set.Ici (0:ℝ) => L (fun i => (t:ℝ) • u i)))
    BddAbove (Set.range L) ∧ polar = 1 ∧ 0 ≤ free - polar ∧ free - polar ≤ (1-x)/m := by
  dsimp only
  let x := Real.exp (-γ * ((m+1 : ℕ) : ℝ))
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hγ.le) (Nat.cast_nonneg _))
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hbulk : Spectrum.bulk m x ≤ ((m+1 : ℕ):ℝ) := by
    rw [Spectrum.bulk, div_le_iff₀ hm0, Nat.cast_add_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (m:ℝ)+1 by positivity)]
  have h := outlier_finite_gain m hm x hx hx1 _ (isotropic_of_rotationInvariant _
      uniformSphere_rotationInvariant) u hu _ hbulk
  have hp := polar_gain_eq_one (uniformSphere (m+1)) (Nat.succ_pos m) u hu
    (Spectrum.values m x) (by simpa using Spectrum.sum_values m hm x) (m+1 : ℕ)
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  dsimp only at h
  rw [hp]
  exact ⟨h.1, rfl, h.2⟩

/-- Subtract the optimized polar gain from the optimized unrestricted gain
at B=m+1, for the width-(m+1) outlier spectrum. -/
def outlierGap (m : ℕ) (γ : ℝ) (u : Fin (m+1) → F) : ℝ :=
  let x := Real.exp (-γ * ((m+1 : ℕ) : ℝ))
  let L := gain (uniformSphere (m+1)) ((m+1 : ℕ) : ℝ)
    (fun i => Spectrum.values m x i • u i)
  sSup (Set.range L) -
    sSup (Set.range (fun t : Set.Ici (0 : ℝ) => L (fun i => (t : ℝ) • u i)))

/-- The gain half of the conference paper's equation (3), allowing a
different output space and singular frame at every width. -/
theorem uniform_outlier_gap_bigO {Y : ℕ → Type*}
    [∀ m, NormedAddCommGroup (Y m)] [∀ m, InnerProductSpace ℝ (Y m)]
    (γ : ℝ) (hγ : 0 < γ) (u : (m : ℕ) → Fin (m+1) → Y m)
    (hu : ∀ m, Orthonormal ℝ (u m)) :
    Asymptotics.IsBigO Filter.atTop (fun m => outlierGap m γ (u m))
      (fun m : ℕ => 1 / Real.sqrt ((m+1 : ℕ) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
  have h := uniform_outlier_gap m hm γ hγ (u m) (hu m)
  have hlo : 0 ≤ outlierGap m γ (u m) := h.2.2.1
  have hhi : outlierGap m γ (u m) ≤
      (1 - Real.exp (-γ * ((m+1 : ℕ) : ℝ))) / m := h.2.2.2
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) := by linarith
  have hdim : 0 < ((m+1 : ℕ) : ℝ) := by positivity
  have hs := Real.sqrt_pos.mpr hdim
  have hsq := Real.sq_sqrt hdim.le
  rw [Nat.cast_add_one] at hsq
  have hroot : Real.sqrt ((m+1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    rw [Nat.cast_add_one] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (m:ℝ)+1 by positivity)]
  rw [Real.norm_eq_abs, abs_of_nonneg hlo, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs)]
  calc
    _ ≤ (1 - Real.exp (-γ * ((m+1 : ℕ) : ℝ))) / m := hhi
    _ ≤ 1 / m := div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-γ * ((m+1 : ℕ) : ℝ))]) hpos.le
    _ ≤ 2 * (1 / Real.sqrt ((m+1 : ℕ) : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ hpos hs]
      simpa using hroot

end
end MuonOutlier.SphereGain
