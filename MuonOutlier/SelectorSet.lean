import MuonOutlier.HalfspaceCap

/-! A common selector for a whole order interval. Positive components with
variable masses compactify the order interval without imposing a mass test. -/
namespace MuonOutlier.SelectorSet
open MeasureTheory Filter Set Halfspace DensityBridge
open scoped NNReal ENNReal
noncomputable section
variable {Ω ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
variable [Fintype ι]

def pieces (σ : FiniteMeasure Ω) : Set (FiniteMeasure Ω × FiniteMeasure Ω) :=
  ({ν | ν.mass≤σ.mass} ×ˢ {η | η.mass≤σ.mass}) ∩ {w | w.1+w.2=σ}

omit [MetricSpace Ω] [BorelSpace Ω] [CompactSpace Ω] in
theorem pair_mem (σ ν η : FiniteMeasure Ω) (h : ν+η=σ) : (ν,η)∈pieces σ := by
  have hs : ν.mass+η.mass=σ.mass := by
    simpa [FiniteMeasure.mass,FiniteMeasure.coeFn_add] using congrArg FiniteMeasure.mass h
  refine ⟨⟨?_,?_⟩,h⟩ <;> change _ ≤ σ.mass <;> rw [←hs]
  · exact le_self_add
  · exact le_add_self

theorem pieces_compact (σ : FiniteMeasure Ω) : IsCompact (pieces σ) := by
  apply IsCompact.inter_right
  · exact (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Ω σ.mass).prod
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Ω σ.mass)
  · exact isClosed_eq (continuous_fst.add continuous_snd) continuous_const

def imageSet (φ : ι→C(Ω,ℝ)) (σ : FiniteMeasure Ω) : Set (ι→ℝ) :=
  (fun z : FiniteMeasure Ω × FiniteMeasure Ω => fun i => ∫ t, φ i t ∂(z.1 : Measure Ω)) '' pieces σ

omit [Fintype ι] in
theorem image_compact (φ : ι→C(Ω,ℝ)) (σ : FiniteMeasure Ω) : IsCompact (imageSet φ σ) := by
  apply (pieces_compact σ).image
  exact continuous_pi fun i => (FiniteMeasure.continuous_integral_continuousMap (φ i)).comp continuous_fst

omit [Fintype ι] in
theorem image_convex (φ : ι→C(Ω,ℝ)) (σ : FiniteMeasure Ω) : Convex ℝ (imageSet φ σ) := by
  rintro _ ⟨⟨μ,ν⟩,h₁,rfl⟩ _ ⟨⟨ξ,η⟩,h₂,rfl⟩ a b ha hb hab
  let A : ℝ≥0 := ⟨a,ha⟩
  let B : ℝ≥0 := ⟨b,hb⟩
  have hs : A+B=1 := NNReal.eq hab
  have hmu : μ+ν=σ := h₁.2
  have hxi : ξ+η=σ := h₂.2
  refine ⟨(A • μ+B • ξ,A • ν+B • η),pair_mem _ _ _ ?_,?_⟩
  · rw [add_add_add_comm,←smul_add,←smul_add,hmu,hxi,←add_smul,hs,one_smul]
  · funext i
    have hi (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable (φ i) μ :=
      (φ i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ z, φ i z ∂((A • μ+B • ξ : FiniteMeasure Ω) : Measure Ω)) = _
    simp only [FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_smul,integral_add_measure (hi _) (hi _),
      integral_smul_nnreal_measure,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rfl

theorem extremizer (φ : ι→C(Ω,ℝ)) (σ : FiniteMeasure Ω) (L : (ι→ℝ)→L[ℝ]ℝ) :
    ∃ y∈imageSet φ σ, L y=∫ z, max (L (fun i=>φ i z)) 0 ∂(σ:Measure Ω) := by
  let Φ := fun z => fun i => φ i z
  let E := {z | 0≤L (Φ z)}
  have hc : Continuous Φ := continuous_pi fun i => (φ i).continuous
  have hm : MeasurableSet E := isClosed_le continuous_const (L.continuous.comp hc) |>.measurableSet
  let ν := σ.restrict E
  let η := σ.restrict Eᶜ
  have hs : ν+η=σ := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.restrict_add_restrict_compl hm (μ:=(σ:Measure Ω))
  have hi : Integrable Φ (ν:Measure Ω) := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ z, Φ z ∂(ν:Measure Ω),⟨(ν,η),pair_mem _ _ _ hs,?_⟩,?_⟩
  · funext i
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι=>ℝ) i).integral_comp_comm hi
  · rw [←L.integral_comp_comm hi]
    change (∫ z in E, L (Φ z) ∂(σ:Measure Ω)) = _
    rw [←integral_indicator hm]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    change E.indicator (fun z=>L (Φ z)) z = max (L (Φ z)) 0
    by_cases hz : z∈E
    · rw [indicator_of_mem hz,max_eq_left hz]
    · rw [indicator_of_notMem hz,max_eq_right (le_of_not_ge (show ¬0≤L (Φ z) from hz))]

theorem selector (φ : ι→C(Ω,ℝ)) (σ : FiniteMeasure Ω) [IsProbabilityMeasure (σ:Measure Ω)]
    {target : ι→ℝ} (h : ∀ L : (ι→ℝ)→L[ℝ]ℝ, L target≤∫ z, max (L (fun i=>φ i z)) 0 ∂(σ:Measure Ω)) :
    ∃ f : Ω→ℝ, Integrable f (σ:Measure Ω) ∧ (∀ᵐ z ∂(σ:Measure Ω),0≤f z ∧ f z≤1) ∧
      ∀ i, Integrable (fun z=>f z*φ i z) (σ:Measure Ω) ∧ (∫ z, f z*φ i z ∂(σ:Measure Ω))=target i := by
  have hw (L : (ι→ℝ)→L[ℝ]ℝ) : ∃ y∈imageSet φ σ, L target≤L y := by
    obtain ⟨y,hy,he⟩ := extremizer φ σ L
    exact ⟨y,hy,he.symm ▸ h L⟩
  obtain ⟨⟨ν,η⟩,hm,he⟩ := Geometry.common_moment_of_directional_witness (image_convex φ σ)
    (image_compact φ σ).isClosed hw
  have hs : ν+η=σ := hm.2
  have hd : (ν:Measure Ω)≤(σ:Measure Ω) := by
    rw [←hs,FiniteMeasure.toMeasure_add]
    exact Measure.le_iff.mpr fun s _=>by rw [Measure.add_apply]; exact le_self_add
  refine ⟨normalizedDensity (ν:Measure Ω) (σ:Measure Ω) 1,?_,?_,?_⟩
  · simpa using (normalized_test hd 1 (integrable_const (1:ℝ))).1
  · simpa using normalized_density_bounds hd 1
  · intro i
    have hi : Integrable (φ i) (ν:Measure Ω) :=
      (φ i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have H := normalized_test hd 1 hi
    exact ⟨H.1,(by simpa using H.2 : _ = ∫ z, φ i z ∂(ν:Measure Ω)).trans (congrFun he i)⟩

end
end MuonOutlier.SelectorSet
