import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! The scalar rotation-path estimate for the short positive slab in Appendix C. -/
namespace MuonOutlier.QuadraticSmallBall
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology
noncomputable section

def clip (v : ℝ) : ℝ := max 0 (min v 1)

theorem clip_mem (v : ℝ) : clip v ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_of_nonpos {v : ℝ} (h : v ≤ 0) : clip v = 0 := by
  unfold clip
  exact max_eq_left ((min_le_left _ _).trans h)

theorem clip_of_one_le {v : ℝ} (h : 1 ≤ v) : clip v = 1 := by simp [clip, min_eq_right h]

private theorem between_clips {x y u : ℝ} (h : u ∈ Ioo (clip x) (clip y)) :
    u ∈ Ioo 0 1 ∧ u ∈ Icc x y := by
  obtain ⟨hl,hr⟩ := h
  have h0 := (clip_mem x).1.trans_lt hl
  have h1 := hr.trans_le (clip_mem y).2
  refine ⟨⟨h0,h1⟩, ?_, ?_⟩
  · by_contra! hh
    unfold clip at hl
    have := (le_max_right 0 (min x 1)).trans_lt hl
    rcases lt_min_iff.mpr ⟨hh,h1⟩ |> not_le_of_gt with h
    exact h this.le
  · by_contra! hh
    have hh' : max 0 (min y 1) < u := max_lt h0 ((min_le_left _ _).trans_lt hh)
    exact (not_lt_of_ge hh'.le) hr

/-- The range inside the open slab covers the interval between the clipped
endpoints. One-dimensional Lipschitz control bounds the length of that image. -/
theorem clipped_path {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) {K : ℝ≥0} (hf : LipschitzWith K f) :
    |clip (f T)-clip (f 0)| ≤ (K:ℝ) * volume.real (Icc 0 T ∩ f ⁻¹' Ioo 0 1) := by
  let A := Icc 0 T ∩ f ⁻¹' Ioo 0 1
  have hfin : volume A ≠ ⊤ := ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono inter_subset_left)
  have hi := hf.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) A
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at hi
  have hbound (a b : ℝ) (hab : a ≤ b) (hsub : Ioo a b ⊆ f '' A) :
      b-a ≤ (K:ℝ)*volume.real A := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)
      ((measure_mono hsub).trans hi)
    simpa only [← measureReal_def, Real.volume_real_Ioo_of_le hab, ENNReal.toReal_mul,
      ENNReal.coe_toReal] using h
  cases le_total (clip (f 0)) (clip (f T)) with
  | inl h =>
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply hbound _ _ h
    intro u hu
    obtain ⟨hs, hmid⟩ := between_clips hu
    obtain ⟨t, ht, hu'⟩ := intermediate_value_Icc hT hf.continuous.continuousOn hmid
    exact ⟨t, ⟨ht, show f t ∈ Ioo 0 1 by rwa [hu']⟩, hu'⟩
  | inr h =>
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    apply hbound _ _ h
    intro u hu
    obtain ⟨hs, hmid⟩ := between_clips hu
    obtain ⟨t, ht, hu'⟩ := intermediate_value_Icc' hT hf.continuous.continuousOn hmid
    exact ⟨t, ⟨ht, show f t ∈ Ioo 0 1 by rwa [hu']⟩, hu'⟩

/-- Maximum speed of a quadratic form along a Gaussian rotation, from the
two sine and cosine coefficients of its derivative. -/
theorem trig_lipschitz (u v w : ℝ) :
    LipschitzWith (Real.sqrt (u^2+v^2)).toNNReal
      (fun t : ℝ => w + (u*cos (2*t) + v*sin (2*t))/2) := by
  let f := fun t : ℝ => w + (u*cos (2*t)+v*sin (2*t))/2
  have he (t : ℝ) : HasDerivAt f (-u*sin (2*t)+v*cos (2*t)) t := by
    have hd := (hasDerivAt_id t).const_mul 2
    convert! (hasDerivAt_const t w).add (((hd.cos.const_mul u).add (hd.sin.const_mul v)).div_const 2) using 1
    dsimp
    ring
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (he t).differentiableAt)
  intro t
  change ‖deriv f t‖₊ ≤ _
  rw [(he t).deriv, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (sqrt_nonneg _)]
  change |-u*sin (2*t)+v*cos (2*t)| ≤ _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith [sq_nonneg (u*cos (2*t)+v*sin (2*t)),
    congrArg (fun a : ℝ => (u^2+v^2)*a) (Real.sin_sq_add_cos_sq (2*t))]

/-- For independent endpoints, a one-sided lower bound on each strict sign
controls the mean change of the clipped observable up to its slab mass. -/
theorem independent_ramp_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hm : Measurable Z)
    (ramp : ℝ → ℝ) (hmeas : Measurable ramp) (hrange : ∀ x, ramp x ∈ Icc 0 1)
    (hlo : ∀ {x}, x ≤ 0 → ramp x = 0) (hhi : ∀ {x}, 1 ≤ x → ramp x = 1)
    {p : ℝ} (hpos : p ≤ μ.real {x | 0 < Z x}) (hneg : p ≤ μ.real {x | Z x < 0}) :
    p - μ.real {x | Z x ∈ Ioo 0 1} ≤
      ∫ a, ∫ b, |ramp (Z b)-ramp (Z a)| ∂μ ∂μ := by
  let B := {x | Z x ∈ Ioo 0 1}
  let L := {x | Z x < 0}
  let H := {x | 1 ≤ Z x}
  have hLm : MeasurableSet L := measurableSet_lt hm measurable_const
  have hHm : MeasurableSet H := measurableSet_le measurable_const hm
  have hH : p - μ.real B ≤ μ.real H := by
    have hs : {x | 0 < Z x} ⊆ B ∪ H := by
      intro x hx
      exact (lt_or_ge (Z x) 1).imp (fun h => ⟨hx,h⟩) id
    linarith [(measureReal_mono (μ := μ) hs).trans (measureReal_union_le B H)]
  have hc : Measurable (fun a => ramp (Z a)) := hmeas.comp hm
  have hint (a : Ω) : Integrable (fun b => |ramp (Z b)-ramp (Z a)|) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' ((continuous_abs.measurable.comp (hc.sub_const _)).aestronglyMeasurable)
    apply ae_of_all
    intro b
    change ‖|ramp (Z b)-ramp (Z a)|‖ ≤ 1
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [(hrange (Z a)).1, (hrange (Z a)).2,
      (hrange (Z b)).1, (hrange (Z b)).2]
  have hjoint : Integrable (fun ab : Ω × Ω => |ramp (Z ab.2)-ramp (Z ab.1)|) (μ.prod μ) := by
    apply (integrable_const (μ := μ.prod μ) (1:ℝ)).mono'
      ((continuous_abs.measurable.comp ((hc.comp measurable_snd).sub (hc.comp measurable_fst))).aestronglyMeasurable)
    apply ae_of_all
    intro ab
    change ‖|ramp (Z ab.2)-ramp (Z ab.1)|‖ ≤ 1
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [(hrange (Z ab.1)).1, (hrange (Z ab.1)).2,
      (hrange (Z ab.2)).1, (hrange (Z ab.2)).2]
  change p - μ.real B ≤ _
  rw [show p-μ.real B = ∫ _ : Ω, (p-μ.real B) ∂μ by simp]
  apply integral_mono (integrable_const _) hjoint.integral_prod_left
  intro a
  let u := ramp (Z a)
  have hu := hrange (Z a)
  have lc := (integrable_const (μ := μ) u).indicator hLm
  have hc' := (integrable_const (μ := μ) (1-u)).indicator hHm
  have bound : (∫ b, L.indicator (fun _ => u) b + H.indicator (fun _ => 1-u) b ∂μ)
      ≤ ∫ b, |ramp (Z b)-u| ∂μ := by
    apply integral_mono (lc.add hc') (hint a)
    intro b
    change L.indicator (fun _ => u) b + H.indicator (fun _ => 1-u) b ≤ |ramp (Z b)-u|
    by_cases hL : b ∈ L
    · have hZ : Z b < 0 := hL
      have hNH : b ∉ H := by change ¬ 1 ≤ Z b; linarith
      rw [indicator_of_mem hL, indicator_of_notMem hNH, hlo hZ.le]
      simpa only [add_zero, zero_sub, abs_neg] using le_abs_self u
    by_cases hH' : b ∈ H
    · have hZ : 1 ≤ Z b := hH'
      rw [indicator_of_notMem hL, indicator_of_mem hH', hhi hZ]
      simpa only [zero_add] using le_abs_self (1-u)
    · simp [indicator_of_notMem hL, indicator_of_notMem hH']
  rw [integral_add lc hc', integral_indicator hLm, integral_indicator hHm,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at bound
  have hL' : p - μ.real B ≤ μ.real L := by linarith [measureReal_nonneg (μ := μ) (s := B)]
  nlinarith [mul_le_mul_of_nonneg_right hL' hu.1,
    mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr hu.2)]

theorem independent_endpoint_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hm : Measurable Z)
    {p : ℝ} (hpos : p ≤ μ.real {x | 0 < Z x}) (hneg : p ≤ μ.real {x | Z x < 0}) :
    p - μ.real {x | Z x ∈ Ioo 0 1} ≤
      ∫ a, ∫ b, |clip (Z b)-clip (Z a)| ∂μ ∂μ :=
  independent_ramp_lower μ hm clip (by unfold clip; fun_prop) clip_mem
    clip_of_nonpos clip_of_one_le hpos hneg

/-- The constants of the rotation proof imply the manuscript's numerical
bound after the exceptional rotation-speed event is removed. -/
theorem slab_constants {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (h : 1/60 - δ ≤ 1/512 + 16*π*d*δ) : 0.014/(1+51*d) ≤ δ := by
  apply (div_le_iff₀ (by positivity : 0 < 1+51*d)).mpr
  nlinarith [mul_nonneg (show 0 ≤ 51-16*π by linarith [pi_lt_d2]) (mul_nonneg hd hδ)]

/-- Integrating occupation time along paths with the same one-time slab
mass gives duration times that mass. The argument is Tonelli on a rectangle. -/
theorem mean_occupation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry F))
    {T δ : ℝ} (hT : 0 ≤ T)
    (hδ : ∀ t, μ.real {w | F w t ∈ Ioo 0 1} = δ) :
    let A := fun w => volume.real (Icc 0 T ∩ (F w) ⁻¹' Ioo 0 1)
    Integrable A μ ∧ (∫ w, A w ∂μ) = T*δ := by
  let ν := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let E := {x : Ω × ℝ | F x.1 x.2 ∈ Ioo 0 1}
  have hE : MeasurableSet E := hm measurableSet_Ioo
  let f := E.indicator (fun _ => (1:ℝ))
  have hi : Integrable f (μ.prod ν) := (integrable_const (1:ℝ)).indicator hE
  have hrow (w : Ω) : (∫ t, f (w,t) ∂ν) = volume.real (Icc 0 T ∩ (F w) ⁻¹' Ioo 0 1) := by
    have he : (fun t => f (w,t)) = ((F w) ⁻¹' Ioo 0 1).indicator (fun _ => (1:ℝ)) := by
      funext t
      rfl
    have hs : MeasurableSet ((F w) ⁻¹' Ioo 0 1) := (hm.comp (measurable_const.prodMk measurable_id)) measurableSet_Ioo
    rw [he, integral_indicator hs,
      setIntegral_const, smul_eq_mul, mul_one]
    simp only [ν, measureReal_restrict_apply hs, inter_comm]
  have hcol (t : ℝ) : (∫ w, f (w,t) ∂μ) = δ := by
    have he : (fun w => f (w,t)) = {w | F w t ∈ Ioo 0 1}.indicator (fun _ => (1:ℝ)) := by
      funext w
      rfl
    have hs : MeasurableSet {w | F w t ∈ Ioo 0 1} := (hm.comp (measurable_id.prodMk measurable_const)) measurableSet_Ioo
    rw [he, integral_indicator hs,
      setIntegral_const, smul_eq_mul, mul_one, hδ]
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [← hrow] using hi.integral_prod_left
  · simp_rw [← hrow]
    rw [← integral_prod f hi, integral_prod_symm f hi]
    simp only [hcol, integral_const, measureReal_restrict_apply_univ, ν,
      Real.volume_real_Icc_of_le hT, sub_zero, smul_eq_mul]

end
end MuonOutlier.QuadraticSmallBall

