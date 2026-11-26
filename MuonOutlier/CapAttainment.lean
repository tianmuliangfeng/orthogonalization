import MuonOutlier.SelectorCriterion
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Attainment of the finite sphere density cap and of the least admissible right slope. -/
namespace MuonOutlier.CapAttainment
open MeasureTheory Set SphereGain SphereRotation Moments MatrixTests PositiveSlope
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ} [NeZero n]
local notation "μ" => uniformSphere n


theorem finite_test {C : Mat n} {f : Direction n→ℝ} {k : ℝ≥0}
    (hf : Feasible μ (coords n) C k f) (L : Test n) :
    let Φ := fun z => asTuple (projector (coords n z))
    L (asTuple C) ≤ (k:ℝ)*(∫ z, max (L (Φ z)) 0 ∂μ) := by
  let Φ := fun z => asTuple (projector (coords n z))
  let ψ := fun z => f z • Φ z
  have hi : Integrable ψ μ := integrable_pi_iff.mpr fun ij => by
    simpa only [ψ,Φ,Pi.smul_apply,smul_eq_mul,asTuple,projector,Matrix.of_apply,mul_assoc] using
      (hf.2.2.2 ij.1 ij.2).1
  have he : (∫ z,ψ z ∂μ)=asTuple C := by
    funext ij
    change (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n × Fin n=>ℝ) ij) (∫ z,ψ z ∂μ)=_
    rw [←(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n × Fin n=>ℝ) ij).integral_comp_comm hi]
    simpa only [ψ,Φ,Pi.smul_apply,smul_eq_mul,asTuple,projector,Matrix.of_apply,mul_assoc,
      ContinuousLinearMap.proj_apply] using (hf.2.2.2 ij.1 ij.2).2
  have hcont : Continuous Φ := continuous_pi fun ij => (coord_continuous ij.1).mul (coord_continuous ij.2)
  have hj : Integrable (fun z=>L (Φ z)) μ := (L.continuous.comp hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change L (asTuple C)≤(k:ℝ)*(∫ z,max (L (Φ z)) 0 ∂μ)
  rw [←he,←L.integral_comp_comm hi,←integral_const_mul]
  apply integral_mono_ae (L.integrable_comp hi) ((hj.sup (integrable_const 0)).const_mul _)
  filter_upwards [hf.2.1] with z hz
  change L (f z • Φ z)≤_
  rw [map_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (le_max_left ..) hz.1).trans
    (mul_le_mul_of_nonneg_right hz.2 (le_max_right ..))

theorem finite_cap {C : Mat n} (ht : C.trace=1) (hfin : cap μ (coords n) C≠⊤) :
    ∃ f : Direction n→ℝ, Measurable f ∧ (∀ z,f z∈Icc 0 (cap μ (coords n) C).toReal) ∧
      Feasible μ (coords n) C (cap μ (coords n) C).toNNReal f := by
  let K := cap μ (coords n) C
  let σ : FiniteMeasure (Direction n) := ⟨μ,inferInstance⟩
  let _ : IsProbabilityMeasure (σ:Measure (Direction n)) := by change IsProbabilityMeasure μ; infer_instance
  let φ := Halfspace.products (coords n) coord_continuous
  have hsupport (L : Test n) : L (asTuple C) ≤ ∫ z,max (0*L (fun i=>φ i z)) (K.toReal*L (fun i=>φ i z)) ∂(σ:Measure _) := by
    let g := fun z=>L (asTuple (projector (coords n z)))
    let I := ∫ z,max (g z) 0 ∂μ
    have hI : 0≤I := integral_nonneg fun _=>le_max_right .. 
    have hh {k : ℝ≥0} {f : Direction n→ℝ} (hf : Feasible μ (coords n) C k f) :
        L (asTuple C)≤(k:ℝ)*I := finite_test hf L
    have hbound : L (asTuple C)≤K.toReal*I := by
      rcases hI.eq_or_lt with hzero | hpos
      · obtain ⟨_,⟨k,f,rfl,hf⟩,_⟩ := (sInf_lt_iff.mp (lt_top_iff_ne_top.mpr hfin))
        simpa [←hzero] using hh hf
      · apply (div_le_iff₀ hpos).mp
        apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
        apply le_sInf
        rintro _ ⟨k,f,rfl,hf⟩
        exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr ((div_le_iff₀ hpos).mpr (hh hf))
    have hs (t : ℝ) : max (0*t) (K.toReal*t)=K.toReal*max t 0 := by
      rw [mul_max_of_nonneg _ _ ENNReal.toReal_nonneg,zero_mul,mul_zero,max_comm]
    change L (asTuple C)≤∫ z,max (0*g z) (K.toReal*g z) ∂μ
    simpa only [hs,integral_const_mul] using hbound
  obtain ⟨f,hi,hb,hm⟩ := SelectorSet.affine_selector φ σ ENNReal.toReal_nonneg hsupport
  have hf : BoxMoment C 0 K.toReal f := by
    refine ⟨hi,hb,fun i j=>?_⟩
    have hx := hm (i,j)
    change Integrable (fun z=>f z*(coord i z*coord j z)) μ ∧ (∫ z,f z*(coord i z*coord j z) ∂μ)=C i j at hx
    simpa only [mul_assoc] using hx
  obtain ⟨g,hgm,hgb,hgf⟩ := PolarSelector.representative ENNReal.toReal_nonneg hf
  exact ⟨g,hgm,hgb,hgf.1,hgf.2.1,(box_trace hgf).trans ht,hgf.2.2⟩

/-- On a finite-cap target the infimum over right slopes is itself a
right slope with a measurable multiplier, including the case A=0. -/
theorem right_slope {S : Mat n} {A τ : ℝ≥0} (ht : S.trace=(τ:ℝ)) (ha : A<τ)
    (hfin : cap μ (coords n) (adjusted S A τ)≠⊤) :
    let C := adjusted S A τ
    let K := cap μ (coords n) C
    let B := A+(τ-A)*K.toNNReal
    minimum S A=(B:ℝ≥0∞) ∧ ∃ h : Direction n→ℝ,
      Measurable h ∧ (∀ z,h z∈Icc (A:ℝ) (B:ℝ)) ∧ BoxMoment S A B h := by
  let C := adjusted S A τ
  let K := cap μ (coords n) C
  let B := A+(τ-A)*K.toNNReal
  have hA : (A:ℝ)<τ := by exact_mod_cast ha
  have hn : (n:ℝ)≠0 := by exact_mod_cast NeZero.ne n
  have href : (reference n).trace=1 := by simp [reference,Matrix.trace_smul,Matrix.trace_one,hn]
  have hc : C.trace=1 := by
    simp only [C,adjusted,Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul,ht,href,mul_one]
    exact inv_mul_cancel₀ (sub_pos.mpr hA).ne'
  obtain ⟨f,_,_,hf⟩ := finite_cap hc hfin
  have hB : (B:ℝ)=(A:ℝ)+((τ:ℝ)-A)*K.toNNReal := by simp [B,NNReal.coe_sub ha.le]
  have hAB : (A:ℝ)≤B := by rw [hB]; exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hA.le) K.toNNReal.property)
  have hbox := from_density hA K.toNNReal f hf
  rw [←hB] at hbox
  change minimum S A=(B:ℝ≥0∞) ∧ _
  refine ⟨?_,PolarSelector.representative hAB hbox⟩
  rw [minimum_formula S A τ ht ha]
  simp only [B,ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_toNNReal hfin,K,C]

end
end MuonOutlier.CapAttainment
