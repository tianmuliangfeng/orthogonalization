import MuonOutlier.ContinuumGaussianLimit

/-! Rigidity of the continuous Gaussian polar-ray comparison in I.1. -/
namespace MuonOutlier.ContinuumGaussian
open Set Real MeasureTheory Filter
open scoped Topology
open MuonOutlier.BlockDual
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Jensen's gap for φ(t)=t-1-log t, evaluated without a qualitative
strict Jensen assumption. Its vanishing makes the input constant a.e. -/
theorem radial_jensen {f : Ω → ℝ} (hi : Integrable f μ) (h1 : ∀ᵐ z ∂μ, 1 ≤ f z) :
    let H := ∫ z, f z ∂μ
    radialRate H ≤ ∫ z, radialRate (f z) ∂μ ∧
    (radialRate H = ∫ z, radialRate (f z) ∂μ → f =ᵐ[μ] fun _ => H) := by
  let H := ∫ z, f z ∂μ
  have hH : 1 ≤ H := by simpa using integral_mono_ae (integrable_const (1:ℝ)) hi h1
  have hp := zero_lt_one.trans_le hH
  have hlog : Integrable (fun z => log (f z)) μ := by
    apply hi.mono' ((Real.measurable_log.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable)
    filter_upwards [h1] with z hz
    change ‖log (f z)‖ ≤ f z
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hz)]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz)]
  let J := fun z => f z/H-1-log (f z)+log H
  have hJ : Integrable J μ := (((hi.div_const H).sub (integrable_const _)).sub hlog).add (integrable_const _)
  have hn : 0 ≤ᵐ[μ] J := by
    filter_upwards [h1] with z hz
    have h := Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hz) hp)
    rw [Real.log_div (zero_lt_one.trans_le hz).ne' hp.ne'] at h
    dsimp [J];linarith
  have he : (∫ z, J z ∂μ) = 2*((∫ z, radialRate (f z) ∂μ)-radialRate H) := by
    dsimp [J,radialRate]
    have h1i : Integrable (fun z => f z/H-1) μ := (hi.div_const H).sub (integrable_const _)
    have h2i : Integrable (fun z => f z/H-1-log (f z)) μ := h1i.sub hlog
    have h3i : Integrable (fun z => f z-1) μ := hi.sub (integrable_const _)
    rw [integral_add h2i (integrable_const _),integral_sub h1i hlog,integral_sub (hi.div_const H) (integrable_const _),
      integral_div,integral_div,integral_sub h3i hlog,integral_sub hi (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    change H/H-1-(∫ z, log (f z) ∂μ)+log H = _
    rw [div_self hp.ne'];dsimp [H];ring
  refine ⟨by linarith [integral_nonneg_of_ae hn],?_⟩
  intro h
  have heq : ∫ z, J z ∂μ = 0 := by rw [he];linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hJ).mp heq
  filter_upwards [h1,hzero] with z hz hzero
  by_contra hne
  have hdiv : f z/H ≠ 1 := fun he => hne ((div_eq_one_iff_eq hp.ne').mp he)
  have hh := Real.log_lt_sub_one_of_pos (div_pos (zero_lt_one.trans_le hz) hp) hdiv
  rw [Real.log_div (zero_lt_one.trans_le hz).ne' hp.ne'] at hh
  change f z/H-1-log (f z)+log H = 0 at hzero
  linarith

theorem positive_budget_strict_nonnegative {a : Ω → ℝ} (ha : Integrable a μ) (hap : ∀ᵐ z ∂μ, 0 ≤ a z)
    (havg : ∫ z, a z ∂μ = 1) {q h b : ℝ} (hq : 0 < q) (hb : budget μ a q = b)
    (hh : 1 ≤ h) (hr : radialRate h = b) :
    sqrt (1/h) ≤ sqrt (∫ z, (a z)^2/w (q*a z) ∂μ) ∧
    (sqrt (1/h) = sqrt (∫ z, (a z)^2/w (q*a z) ∂μ) ↔ a =ᵐ[μ] fun _ => 1) := by
  let W := fun z => w (q*a z)
  let H := ∫ z, W z ∂μ
  let V := ∫ z, (a z)^2/W z ∂μ
  have hi := w_integrable μ ha q
  have h1 z : 1 ≤ W z := (w_properties _).1
  have hH : 1 ≤ H := by
    simpa using integral_mono_ae (integrable_const (1:ℝ)) hi (Eventually.of_forall h1)
  have hp := zero_lt_one.trans_le hH
  have hhpos := zero_lt_one.trans_le hh
  obtain ⟨hjen,hrigid⟩ := radial_jensen μ hi (Eventually.of_forall h1)
  change radialRate H ≤ budget μ a q at hjen
  have hHh : H ≤ h := le_of_not_gt (fun hlt => ((radialRate_strict hh hlt).not_ge) (hr ▸ hb ▸ hjen))
  have hsq := (gain_identity μ ha hq).1
  have htest z : (2/H)*a z-(1/H^2)*W z ≤ (a z)^2/W z := by
    have hWp := zero_lt_one.trans_le (h1 z)
    apply (le_div_iff₀ hWp).mpr
    have hs := sq_nonneg (H*a z-W z)
    field_simp [hp.ne'];nlinarith
  have hc := integral_mono ((ha.const_mul (2/H)).sub (hi.const_mul (1/H^2))) hsq htest
  change (∫ z, (2/H)*a z-(1/H^2)*W z ∂μ) ≤ V at hc
  rw [integral_sub (ha.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,havg,mul_one] at hc
  have hvid : 1/H ≤ V := by
    change 2/H-(1/H^2)*H ≤ V at hc
    rwa [show 2/H-1/H^2*H=1/H by field_simp [hp.ne'];ring] at hc
  have hcap : 1/h ≤ 1/H := div_le_div_of_nonneg_left zero_le_one hp hHh
  have hposV := (div_pos zero_lt_one hhpos).le.trans (hcap.trans hvid)
  exact ⟨sqrt_le_sqrt (hcap.trans hvid),by
    constructor
    · intro heq
      have hv : 1/h=V := (Real.sq_sqrt (div_pos zero_lt_one hhpos).le).symm.trans
        ((congrArg (fun t : ℝ => t^2) heq).trans (Real.sq_sqrt hposV))
      have hsame : H=h := by
        by_contra he
        have hl := one_div_lt_one_div_of_lt hp (lt_of_le_of_ne hHh he)
        linarith
      have hWr : W =ᵐ[μ] fun _ => H := hrigid (show radialRate H=budget μ a q from hsame ▸ hr.trans hb.symm)
      let c := sqrt (H^2-H)/q
      have hconst : a =ᵐ[μ] fun _ => c := by
        filter_upwards [hWr,hap] with z hW hz
        have hws := (w_properties (q*a z)).2.1
        change W z^2-W z=(q*a z)^2 at hws
        rw [hW] at hws
        dsimp [c]; rw [hws,Real.sqrt_sq (mul_nonneg hq.le hz)]
        field_simp
      have hval : c=1 := by simpa using (integral_congr_ae hconst).symm.trans havg
      simpa only [hval] using hconst
    · intro hflat
      let v := w q
      have hv : W =ᵐ[μ] fun _ => v := hflat.mono (fun z he => by simp [W,v,he])
      have hu : H=v := by simpa [H] using integral_congr_ae hv
      have hconst : budget μ a q = radialRate v := by
        simpa [budget,W] using integral_congr_ae (hv.mono (fun z he => congrArg radialRate he))
      have hfix : v=h := by
        rcases lt_trichotomy v h with h1'|h1'|h1'
        · linarith [radialRate_strict (w_properties _).1 h1']
        · exact h1'
        · linarith [radialRate_strict hh h1']
      congr 1
      have he : V=1/v := by
        simpa [V] using integral_congr_ae (hflat.and hv |>.mono (fun z he => show a z^2/W z=1/v by rw [he.1,he.2];norm_num))
      exact hfix ▸ he.symm⟩

theorem positive_budget_strict {a : Ω → ℝ} (ha : Integrable a μ) (hap : ∀ᵐ z ∂μ, 0 < a z)
    (havg : ∫ z, a z ∂μ = 1) {q h b : ℝ} (hq : 0 < q) (hb : budget μ a q = b)
    (hh : 1 ≤ h) (hr : radialRate h = b) :
    sqrt (1/h) ≤ sqrt (∫ z, (a z)^2/w (q*a z) ∂μ) ∧
    (sqrt (1/h) = sqrt (∫ z, (a z)^2/w (q*a z) ∂μ) ↔ a =ᵐ[μ] fun _ => 1) :=
  positive_budget_strict_nonnegative μ ha (hap.mono fun _ h => h.le) havg hq hb hh hr

/-- At zero budget the continuous Gaussian gain is the L² norm. It
exceeds one exactly for a profile different from one on a nonnull set. -/
theorem zero_budget_strict {a : Ω → ℝ} (ha : Integrable a μ)
    (hs : Integrable (fun z => (a z)^2) μ) (havg : ∫ z, a z ∂μ = 1) :
    1 ≤ sqrt (∫ z, (a z)^2 ∂μ) ∧ (sqrt (∫ z, (a z)^2 ∂μ) = 1 ↔ a =ᵐ[μ] fun _ => 1) := by
  let f := fun z => (a z-1)^2
  have hei z : f z = a z^2-2*a z+1 := by dsimp [f];ring
  have hfi : Integrable f μ := ((hs.sub (ha.const_mul 2)).add (integrable_const _)).congr
    (Eventually.of_forall (fun z => (hei z).symm))
  have hn z : 0 ≤ f z := sq_nonneg _
  have hiden : (∫ z, f z ∂μ) = (∫ z, a z^2 ∂μ)-1 := by
    have hfun : Integrable (fun z => a z^2-2*a z) μ := hs.sub (ha.const_mul 2)
    simp only [hei,integral_add hfun (integrable_const _),integral_sub hs (ha.const_mul 2),integral_const_mul,
      havg,integral_const,probReal_univ,one_smul]; ring
  have hlow : 1 ≤ ∫ z, a z^2 ∂μ := by linarith [show 0 ≤ ∫ z, f z ∂μ from MeasureTheory.integral_nonneg hn]
  refine ⟨by simpa using Real.sqrt_le_sqrt hlow,?_⟩
  constructor
  · intro hh
    have hz : ∫ z, f z ∂μ = 0 := by
      have hs := Real.sq_sqrt (zero_le_one.trans hlow)
      rw [hh] at hs; linarith
    have he := (integral_eq_zero_iff_of_nonneg hn hfi).mp hz
    filter_upwards [he] with z h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  · intro h
    have hI : (∫ z, a z^2 ∂μ) = 1 := by
      simpa using integral_congr_ae (h.mono (fun z hz => show a z^2=(1:ℝ) by rw [hz];norm_num))
    simp [hI]

end MuonOutlier.ContinuumGaussian
