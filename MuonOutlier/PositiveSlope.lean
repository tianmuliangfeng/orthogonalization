import MuonOutlier.SphereRotation

/-! Trace and affine normalization of finite selectors at a positive left slope. -/
namespace MuonOutlier.PositiveSlope
open Set Filter MeasureTheory SphereGain SphereRotation Moments Matrix
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ} [NeZero n]
local notation "μ" => uniformSphere n
abbrev Mat (n:ℕ) := Matrix (Fin n) (Fin n) ℝ

def BoxMoment (S : Mat n) (A B : ℝ) (h : Direction n→ℝ) : Prop :=
  Integrable h μ ∧ (∀ᵐ z ∂μ, A≤h z ∧ h z≤B) ∧ ∀ i j,
    Integrable (fun z=>h z*coord i z*coord j z) μ ∧ (∫ z,h z*coord i z*coord j z ∂μ)=S i j

def minimum (S : Mat n) (A : ℝ≥0) : ℝ≥0∞ :=
  sInf {b | ∃ (B : ℝ≥0) (h : Direction n→ℝ),b=(B:ℝ≥0∞) ∧ BoxMoment S A B h}

def reference (n : ℕ) : Mat n := (n:ℝ)⁻¹ • 1

def adjusted (S : Mat n) (A τ : ℝ) := (τ-A)⁻¹ • (S-A • reference n)

theorem coord_reference (i j : Fin n) : (∫ z, coord i z*coord j z ∂μ)=reference n i j := by
  rw [isotropic_of_rotationInvariant _ uniformSphere_rotationInvariant i j]
  by_cases h : i=j <;> simp [reference,h]

theorem coord_int (i j : Fin n) : Integrable (fun z=>coord i z*coord j z) μ :=
  ((coord_continuous i).mul (coord_continuous j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [NeZero n] in
theorem box_trace {S : Mat n} {A B : ℝ} {h : Direction n→ℝ} (H : BoxMoment S A B h) :
    (∫ z,h z ∂μ)=S.trace := by
  rw [Matrix.trace]
  simp only [Matrix.diag,←fun i => (H.2.2 i i).2]
  rw [← integral_finsetSum _ (fun i _=>(H.2.2 i i).1)]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by simp [mul_assoc,←sq,←Finset.mul_sum,coord_sq_sum]

theorem box_bounds {S : Mat n} {A B : ℝ} {h : Direction n→ℝ} (H : BoxMoment S A B h) :
    A≤S.trace ∧ S.trace≤B := by
  have h₁ := integral_mono_ae (integrable_const A) H.1 (H.2.1.mono (fun _ h=>h.1))
  have h₂ := integral_mono_ae H.1 (integrable_const B) (H.2.1.mono (fun _ h=>h.2))
  simpa [box_trace H] using And.intro h₁ h₂

/-- Taking an affine combination with the constant density transforms each
physical second-moment entry with the same coefficients. -/
theorem affine_integral {h : Direction n→ℝ} (a d : ℝ) (i j : Fin n)
    (hi : Integrable (fun z=>h z*coord i z*coord j z) μ) :
    let v := fun z=>(a+d*h z)*coord i z*coord j z
    Integrable v μ ∧ (∫ z,v z ∂μ)=a*reference n i j+d*(∫ z,h z*coord i z*coord j z ∂μ) := by
  have he (z : Direction n) : (a+d*h z)*coord i z*coord j z =
      a*(coord i z*coord j z)+d*(h z*coord i z*coord j z) := by ring
  simp only [he]
  have hf := (coord_int i j).const_mul a
  have hg := hi.const_mul d
  exact ⟨hf.add hg,by rw [integral_add hf hg,integral_const_mul,integral_const_mul,coord_reference]⟩

theorem from_density {S : Mat n} {A τ : ℝ} (hA : A<τ) (K : ℝ≥0) (f : Direction n→ℝ)
    (H : Feasible μ (coords n) (adjusted S A τ) K f) :
    BoxMoment S A (A+(τ-A)*K) (fun z=>A+(τ-A)*f z) := by
  have hd := sub_pos.mpr hA
  refine ⟨(integrable_const A).add (H.1.const_mul _),?_,?_⟩
  · filter_upwards [H.2.1] with z hz
    exact ⟨le_add_of_nonneg_right (mul_nonneg hd.le hz.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 hd.le)⟩
  · intro i j
    have h := affine_integral (h:=f) A (τ-A) i j (H.2.2.2 i j).1
    refine ⟨h.1,h.2.trans ?_⟩
    rw [show (∫ z,f z*coord i z*coord j z ∂μ)=adjusted S A τ i j from (H.2.2.2 i j).2]
    simp only [adjusted,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    field_simp [hd.ne']
    ring

theorem to_density {S : Mat n} {A τ B : ℝ} (hA : A<τ) (ht : S.trace=τ) {h : Direction n→ℝ}
    (H : BoxMoment S A B h) {K : ℝ≥0} (hK : (K:ℝ)=(B-A)/(τ-A)) :
    Feasible μ (coords n) (adjusted S A τ) K (fun z=>(h z-A)/(τ-A)) := by
  have hd := sub_pos.mpr hA
  have hm := (box_trace H).trans ht
  refine ⟨(H.1.sub (integrable_const A)).div_const _,?_,?_,?_⟩
  · filter_upwards [H.2.1] with z hz
    exact ⟨div_nonneg (sub_nonneg.mpr hz.1) hd.le,hK ▸ div_le_div_of_nonneg_right (sub_le_sub_right hz.2 _) hd.le⟩
  · rw [integral_div,integral_sub H.1 (integrable_const A),hm]
    simp [hd.ne']
  · intro i j
    have he (z : Direction n) : (h z-A)/(τ-A)= -A/(τ-A)+(τ-A)⁻¹*h z := by ring
    simp only [he]
    have HA := affine_integral (h:=h) (-A/(τ-A)) ((τ-A)⁻¹) i j (H.2.2 i j).1
    refine ⟨HA.1,HA.2.trans ?_⟩
    rw [(H.2.2 i j).2]
    simp only [adjusted,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring

end
end MuonOutlier.PositiveSlope
