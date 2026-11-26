import MuonOutlier.SpectralBlockLaw
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Group.Prod

/-! Beta law of the ratio of two independent gamma variables at unit rate. -/
namespace MuonOutlier.BetaRatio
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

theorem density_factor {a b t u : ℝ} (ha : 0<a) (hb : 0<b) (ht : 0<t) (hu : u∈Ioo 0 1) :
    t*gammaPDFReal a 1 (t*u)*gammaPDFReal b 1 (t*(1-u)) =
      gammaPDFReal (a+b) 1 t * betaPDFReal a b u := by
  have h1 := sub_pos.mpr hu.2
  have hpow : t*t^(a-1)*t^(b-1) = t^(a+b-1) := by
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  simp only [gammaPDFReal, ite_eq_left (mul_pos ht hu.1).le, ite_eq_left (mul_pos ht h1).le, ite_eq_left ht.le,
    betaPDFReal,ite_eq_left (show 0<u ∧ u<1 from hu),one_rpow,one_mul,Real.mul_rpow ht.le hu.1.le,Real.mul_rpow ht.le h1.le,
    beta]
  have hex : exp (-(t*u))*exp (-(t*(1-u))) = exp (-t) := by rw [← Real.exp_add]; congr 1; ring
  field_simp [(Gamma_pos_of_pos ha).ne',(Gamma_pos_of_pos hb).ne',(Gamma_pos_of_pos (add_pos ha hb)).ne']
  rw [← hpow,← hex]
  ring

theorem scaled_lintegral {t : ℝ} (ht : 0<t) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ u, ENNReal.ofReal t*f (t*u) := by
  have hm := Measure.map_addHaar_smul (volume : Measure ℝ) ht.ne'
  rw [lintegral_const_mul _ (show Measurable (fun u : ℝ => f (t*u)) from hf.comp (by fun_prop))]
  change _ = ENNReal.ofReal t * ∫⁻ u, f (t • u)
  rw [← lintegral_map hf (show Measurable (fun u : ℝ => t • u) by fun_prop), hm,
    Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr ht),lintegral_smul_measure]
  simp [← mul_assoc, ← ENNReal.ofReal_mul ht.le, ht.ne']

def kernel (a b : ℝ) (f : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  gammaPDF a 1 p.1 * gammaPDF b 1 p.2 * f (p.1/(p.1+p.2))

theorem measurable_kernel (a b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (kernel a b f) := by unfold kernel gammaPDF; fun_prop

theorem slice {a b : ℝ} (ha : 0<a) (hb : 0<b) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (t : ℝ) (ht : t ≠ 0) :
    (∫⁻ x : ℝ, kernel a b f (x,-x+t)) =
      gammaPDF (a+b) 1 t * ∫⁻ u, betaPDF a b u*f u := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [gammaPDF_of_neg ht, zero_mul]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ fun x => by
      rcases lt_or_ge x 0 with hx | hx
      · simp [kernel, gammaPDF_of_neg hx]
      · simp [kernel, gammaPDF_of_neg (show -x+t < 0 by linarith)]
  · rw [scaled_lintegral ht (fun x : ℝ => kernel a b f (x,-x+t)) ((measurable_kernel a b hf).comp (by fun_prop)),
      ← lintegral_const_mul _ (show Measurable (fun u : ℝ => betaPDF a b u*f u) by unfold betaPDF; fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0,Measure.ae_ne (volume : Measure ℝ) 1] with u hu0 hu1
    have heq : -(t*u)+t=t*(1-u) := by ring
    have hs : t*u+(-(t*u)+t)=t := by ring
    rw [kernel,hs,mul_div_cancel_left₀ _ ht.ne',heq]
    by_cases hu : u∈Ioo 0 1
    · calc
        _ = (ENNReal.ofReal t*gammaPDF a 1 (t*u)*gammaPDF b 1 (t*(1-u)))*f u := by ac_rfl
        _ = _ := by
          unfold gammaPDF betaPDF
          rw [← ENNReal.ofReal_mul ht.le,← ENNReal.ofReal_mul (mul_nonneg ht.le (gammaPDFReal_nonneg ha one_pos _)),
            density_factor ha hb ht hu,ENNReal.ofReal_mul (gammaPDFReal_nonneg (add_pos ha hb) one_pos _)]
          ac_rfl
    · rcases lt_or_gt_of_ne hu0 with h | h
      · simp [gammaPDF_of_neg (mul_neg_of_pos_of_neg ht h),betaPDF_eq_zero_of_nonpos h.le]
      · have hgt : 1<u := lt_of_le_of_ne (le_of_not_gt (fun h' => hu ⟨h,h'⟩)) hu1.symm
        simp [gammaPDF_of_neg (mul_neg_of_pos_of_neg ht (sub_neg.mpr hgt)),betaPDF_eq_zero_of_one_le hgt.le]

/-- Pushforward under (x,y) ↦ x/(x+y). The thinned endpoint densities do not
affect the change of variables, since singleton slices have zero Lebesgue measure. -/
theorem gamma_ratio {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun p => p.1/(p.1+p.2)) = betaMeasure a b := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop),gammaMeasure,gammaMeasure,
    prod_withDensity (by unfold gammaPDF; fun_prop) (by unfold gammaPDF; fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by unfold gammaPDF; fun_prop) (by fun_prop),
    betaMeasure,lintegral_withDensity_eq_lintegral_mul _ (by unfold betaPDF; fun_prop) hf]
  change (∫⁻ p, kernel a b f p ∂(volume.prod volume)) = _
  rw [← (measurePreserving_prod_neg_add_swap (volume : Measure ℝ) volume).lintegral_comp (measurable_kernel a b hf),
    lintegral_prod (fun p : ℝ × ℝ => kernel a b f (p.2,-p.2+p.1)) ((measurable_kernel a b hf).comp (by fun_prop)).aemeasurable]
  calc
    _ = ∫⁻ t : ℝ, gammaPDF (a+b) 1 t*(∫⁻ u, betaPDF a b u*f u) :=
      lintegral_congr_ae ((Measure.ae_ne (volume : Measure ℝ) 0).mono fun x hx => slice ha hb hf x hx)
    _ = _ := by rw [lintegral_mul_const _ (by unfold gammaPDF; fun_prop),lintegral_gammaPDF_eq_one (add_pos ha hb) one_pos,one_mul]; rfl

open SpectralBlockLaw SphereGain AngularProbability

/-- Squared projection of a Haar unit vector on the first of two nonempty
coordinate blocks, for every orthonormal coordinate labeling. -/
theorem sphere_projection {m : ℕ} {I : Fin 2 → Type*} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (e : (Σ j, I j) ≃ Fin (m+1)) :
    (uniformSphere (m+1)).map (fun z => blockEnergy e z.val 0) =
      betaMeasure ((Fintype.card (I 0):ℝ)/2) ((Fintype.card (I 1):ℝ)/2) := by
  let μ := fun j : Fin 2 => gammaMeasure ((Fintype.card (I j):ℝ)/2) 1
  have (j : Fin 2) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_gammaMeasure (half_pos (Nat.cast_pos.mpr Fintype.card_pos)) one_pos
  have hpair := (measurePreserving_piFinTwo μ).map_eq
  let r := fun p : ℝ × ℝ => p.1/(p.1+p.2)
  have hr : Measurable r := by unfold r; fun_prop
  have hE : Measurable (fun z : Direction (m+1) => blockEnergy e z.val) := (measurable_blockEnergy e).comp measurable_subtype_coe
  have h := sphere_energy_law e (d:=2) (by norm_num)
  simp only [show (2:ℝ)/2=1 by norm_num] at h
  change (uniformSphere (m+1)).map (fun z => blockEnergy e z.val) = (Measure.pi μ).map proportions at h
  calc
    _ = ((uniformSphere (m+1)).map (fun z => blockEnergy e z.val)).map (Function.eval 0) :=
      (Measure.map_map (measurable_pi_apply 0) hE).symm
    _ = (Measure.pi μ).map ((Function.eval 0) ∘ proportions) := by rw [h,Measure.map_map (measurable_pi_apply 0) measurable_proportions]
    _ = (Measure.pi μ).map (r ∘ MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) := by
      congr 1; funext x
      simp [proportions,total,Fin.sum_univ_two,r,MeasurableEquiv.piFinTwo_apply]
    _ = ((μ 0).prod (μ 1)).map r := by rw [← hpair, Measure.map_map hr (MeasurableEquiv.piFinTwo _).measurable]
    _ = _ := gamma_ratio (half_pos (Nat.cast_pos.mpr Fintype.card_pos)) (half_pos (Nat.cast_pos.mpr Fintype.card_pos))

end
end MuonOutlier.BetaRatio

