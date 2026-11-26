import MuonOutlier.TwoBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact optimizer and quadratic discretization error for the Specht exponent. -/
namespace MuonOutlier.Specht
open Real Set
noncomputable section

def mean (κ t : ℝ) := 1+(κ-1)*t
def upperMass (κ t : ℝ) := κ*t/mean κ t
def exponent (κ t : ℝ) := log (mean κ t)-t*log κ
def peak (κ : ℝ) := (log κ)⁻¹-(κ-1)⁻¹
def constant (κ : ℝ) := (κ-1)/(exp 1*log κ)*κ^((κ-1)⁻¹)

theorem peak_mem {κ : ℝ} (hk : 1<κ) : peak κ∈Ioo 0 1 := by
  have h := log_pos hk
  have h' := sub_pos.mpr hk
  have hlt := log_lt_sub_one_of_pos (zero_lt_one.trans hk) hk.ne'
  have hlt' := log_lt_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hk)) (inv_ne_one.mpr hk.ne')
  rw [log_inv] at hlt'
  constructor
  · exact sub_pos.mpr ((inv_lt_inv₀ h' h).mpr hlt)
  · unfold peak
    have hprod := mul_lt_mul_of_pos_right hlt' (zero_lt_one.trans hk)
    rw [sub_mul,inv_mul_cancel₀ (zero_lt_one.trans hk).ne',one_mul] at hprod
    apply (mul_lt_mul_iff_left₀ (mul_pos h h')).mp
    calc
      ((log κ)⁻¹-(κ-1)⁻¹)*(log κ*(κ-1)) = κ-1-log κ := by
        field_simp [h.ne',h'.ne']
      _ < 1*(log κ*(κ-1)) := by nlinarith

theorem mean_peak {κ : ℝ} (hk : 1<κ) : mean κ (peak κ)=(κ-1)/log κ := by
  unfold mean peak
  field_simp [(log_pos hk).ne',(sub_pos.mpr hk).ne']
  ring

theorem vertex_rate {κ t : ℝ} (hk : 1<κ) (ht : t∈Ioo 0 1) :
    TwoBlock.rate t (upperMass κ t)=exponent κ t/2 := by
  have hd : 0<mean κ t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk.le) ht.1.le)
  have hk0 : 0<κ := zero_lt_one.trans hk
  have h1 : 1-upperMass κ t=(1-t)/mean κ t := by
    unfold upperMass
    field_simp [hd.ne']
    unfold mean
    ring
  rw [TwoBlock.rate,h1,upperMass,log_div (mul_pos hk0 ht.1).ne' hd.ne',
    log_div (sub_pos.mpr ht.2).ne' hd.ne',log_mul hk0.ne' ht.1.ne',exponent]
  ring

theorem peak_exponent {κ : ℝ} (hk : 1<κ) : exponent κ (peak κ)=log (constant κ) := by
  have hk0 := zero_lt_one.trans hk
  have hc := sub_pos.mpr hk
  have hl := log_pos hk
  rw [exponent,mean_peak hk,constant,log_mul (div_pos hc (mul_pos (exp_pos _) hl)).ne' (rpow_pos_of_pos hk0 _).ne',
    log_div hc.ne' (mul_pos (exp_pos _) hl).ne',log_mul (exp_pos _).ne' hl.ne',
    log_exp,log_rpow hk0,log_div hc.ne' hl.ne',peak]
  field_simp [hc.ne',hl.ne']
  ring

theorem gap_identity {κ t : ℝ} (hk : 1<κ) (ht : 0≤t) :
    let z := mean κ t/mean κ (peak κ)
    exponent κ (peak κ)-exponent κ t=z-1-log z := by
  have hd : 0<mean κ t := by unfold mean; positivity
  have hc := sub_pos.mpr hk
  have hl := log_pos hk
  simp only [exponent,mean_peak hk,log_div hd.ne' (div_pos hc hl).ne']
  unfold peak mean
  field_simp [hc.ne',hl.ne']
  ring

theorem gap_bounds {κ t : ℝ} (hk : 1<κ) (ht : 0≤t) :
    let z := mean κ t/mean κ (peak κ)
    0≤exponent κ (peak κ)-exponent κ t ∧
      exponent κ (peak κ)-exponent κ t ≤ (z-1)^2/z := by
  let z := mean κ t/mean κ (peak κ)
  have hz : 0<z := by
    dsimp only [z]; rw [mean_peak hk]
    exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk.le) ht)) (div_pos (sub_pos.mpr hk) (log_pos hk))
  have h:= gap_identity hk ht
  change exponent κ (peak κ)-exponent κ t=z-1-log z at h
  change _ ∧ _ ≤ (z-1)^2/z
  rw [h]
  refine ⟨by linarith [log_le_sub_one_of_pos hz],?_⟩
  apply (le_div_iff₀ hz).mpr
  have hh := mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos hz) hz.le
  rw [sub_mul,inv_mul_cancel₀ hz.ne',one_mul] at hh
  nlinarith

end
end MuonOutlier.Specht
