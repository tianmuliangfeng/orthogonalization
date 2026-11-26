import MuonOutlier.SelectorSet

/-! The support inequalities at a kink select one measurable multiplier
simultaneously for all coordinate moments, including a smooth kink. -/
namespace MuonOutlier.SelectorSet
open MeasureTheory Set Filter
noncomputable section
variable {Ω ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [Fintype ι]

theorem affine_selector (φ : ι→C(Ω,ℝ)) (σ : FiniteMeasure Ω) [IsProbabilityMeasure (σ:Measure Ω)]
    {a b : ℝ} (hab : a≤b) {target : ι→ℝ}
    (hh : ∀ L : (ι→ℝ)→L[ℝ]ℝ, L target≤∫ z, max (a*L (fun i=>φ i z)) (b*L (fun i=>φ i z)) ∂(σ:Measure Ω)) :
    ∃ h : Ω→ℝ, Integrable h (σ:Measure Ω) ∧ (∀ᵐ z ∂(σ:Measure Ω),a≤h z ∧ h z≤b) ∧
       ∀ i, Integrable (fun z=>h z*φ i z) (σ:Measure Ω) ∧ (∫ z, h z*φ i z ∂(σ:Measure Ω))=target i := by
  let μ : Measure Ω := σ
  let Φ := fun z => fun i => φ i z
  let Ψ : ι→C(Ω,ℝ) := fun i => (b-a) • φ i
  let v := ∫ z, Φ z ∂μ
  have hc : Continuous Φ := continuous_pi fun i => (φ i).continuous
  have hi : Integrable Φ μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΨ (z : Ω) : (fun i=>Ψ i z)=(b-a) • Φ z := rfl
  have hcoord (i : ι) : (∫ z, φ i z ∂μ)=v i := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι=>ℝ) i).integral_comp_comm hi
  have hsup (L : (ι→ℝ)→L[ℝ]ℝ) : L (target-a • v) ≤ ∫ z, max (L (fun i=>Ψ i z)) 0 ∂μ := by
    let g := fun z=>L (Φ z)
    have hg : Integrable g μ := (L.continuous.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun z=>max ((b-a)*g z) 0) μ := (hg.const_mul _).sup (integrable_const _)
    have he (t : ℝ) : max (a*t) (b*t)=a*t+max ((b-a)*t) 0 := by
      by_cases h : 0≤t
      · rw [max_eq_right (mul_le_mul_of_nonneg_right hab h),max_eq_left (mul_nonneg (sub_nonneg.mpr hab) h)]
        ring
      · have h' := le_of_not_ge h
        rw [max_eq_left (mul_le_mul_of_nonpos_right hab h'),max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) h'),add_zero]
    have h := hh L
    change L target ≤ ∫ z, max (a*g z) (b*g z) ∂μ at h
    simp only [he,integral_add (hg.const_mul _) hi2,integral_const_mul] at h
    have hv : (∫ z, g z ∂μ)=L v := L.integral_comp_comm hi
    rw [hv] at h
    simp only [map_sub,map_smul,smul_eq_mul,hΨ]
    exact sub_le_iff_le_add'.mpr h
  obtain ⟨f,hfi,hf,hM⟩ := selector Ψ σ hsup
  let g := fun z=>a+(b-a)*f z
  refine ⟨g,(integrable_const _).add (hfi.const_mul _),?_,?_⟩
  · filter_upwards [hf] with z hz
    dsimp [g]
    have h1 := mul_nonneg (sub_nonneg.mpr hab) hz.1
    have h2 := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hab)
    constructor <;> linarith
  · intro i
    have hφ : Integrable (φ i) μ := (φ i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he (z : Ω) : g z*φ i z=a*φ i z+f z*Ψ i z := by change (a+(b-a)*f z)*_=a*_+f z*((b-a)*_); ring
    simp only [he]
    refine ⟨(hφ.const_mul _).add (hM i).1,?_⟩
    change (∫ z, a*φ i z+f z*Ψ i z ∂μ) = _
    rw [integral_add (hφ.const_mul a) (hM i).1,integral_const_mul,hcoord,(hM i).2]
    change a*v i+(target i-a*v i)=target i
    ring

end
end MuonOutlier.SelectorSet
