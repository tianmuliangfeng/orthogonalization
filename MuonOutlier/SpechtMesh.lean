import MuonOutlier.SpechtExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative loss of exponent when rounding its real maximizer. -/
namespace MuonOutlier.Specht
open Real Set Filter
open scoped Topology
noncomputable section

theorem normalized_mean {κ t : ℝ} (hk : 1<κ) :
    mean κ t/mean κ (peak κ)-1=log κ*(t-peak κ) := by
  rw [mean_peak hk]
  unfold mean peak
  field_simp [(sub_pos.mpr hk).ne',(log_pos hk).ne']
  ring

theorem bounds_by_square {κ t : ℝ} (hk : 1<κ) (ht : t∈Icc 0 1) :
    (log κ*(t-peak κ))^2 ≤ (sqrt κ+1)^2*(exponent κ (peak κ)-exponent κ t) ∧
    exponent κ (peak κ)-exponent κ t ≤ κ*(log κ*(t-peak κ))^2 := by
  let M := mean κ (peak κ)
  let z := mean κ t/M
  have hme {u:ℝ} (hu : u∈Icc 0 1) : 1≤mean κ u ∧ mean κ u≤κ := by
    unfold mean
    exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hk.le) hu.1],
      by linarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hk.le)]⟩
  have hM := hme (u:=peak κ) ⟨(peak_mem hk).1.le,(peak_mem hk).2.le⟩
  have hT := hme ht
  have hm : 0<M := zero_lt_one.trans_le hM.1
  have hz : 0<z := div_pos (zero_lt_one.trans_le hT.1) hm
  have hzlo : 1≤κ*z := by
    change 1≤κ*(mean κ t/M)
    rw [←mul_div_assoc,one_le_div hm]
    exact hM.2.trans (by simpa using mul_le_mul_of_nonneg_left hT.1 (zero_lt_one.trans hk).le)
  have hzhi : z≤κ := by
    apply (div_le_iff₀ hm).mpr
    exact hT.2.trans (by simpa using mul_le_mul_of_nonneg_left hM.1 (zero_lt_one.trans hk).le)
  have hid : z-1=log κ*(t-peak κ) := normalized_mean hk
  rw [←hid]
  have hgap : (sqrt z-1)^2 ≤ exponent κ (peak κ)-exponent κ t := by
    rw [gap_identity hk ht.1]
    change (sqrt z-1)^2≤z-1-log z
    have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hz)
    rw [log_sqrt hz.le] at hh
    nlinarith [sq_sqrt hz.le]
  constructor
  · calc
      (z-1)^2 = (sqrt z+1)^2*(sqrt z-1)^2 := by rw [←mul_pow]; congr 1; nlinarith [sq_sqrt hz.le]
      _ ≤ (sqrt κ+1)^2*(exponent κ (peak κ)-exponent κ t) :=
        mul_le_mul (by nlinarith [sqrt_le_sqrt hzhi,sq_sqrt hz.le,sq_sqrt (zero_lt_one.trans hk).le]) hgap
          (sq_nonneg _) (sq_nonneg _)
  · exact (gap_bounds hk ht.1).2.trans ((div_le_iff₀ hz).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right hzlo (sq_nonneg (z-1))]))

theorem coarse_localization {κ : ℝ} (hk : 1<κ) {t : ℕ→ℝ} (ht : ∀ᶠ i in atTop,t i∈Icc 0 1)
    (h : Tendsto (fun i=>exponent κ (peak κ)-exponent κ (t i)) atTop (𝓝 0)) :
    Tendsto t atTop (𝓝 (peak κ)) := by
  have hB := h.const_mul ((sqrt κ+1)^2)
  rw [mul_zero] at hB
  have hl := log_pos hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht,hB.eventually_lt_const (sq_pos_of_pos (mul_pos hl hε))] with n htn hn
  rw [Real.dist_eq,abs_lt]
  have hq := ((bounds_by_square hk htn).1.trans_lt hn)
  constructor <;> nlinarith only [sq_lt_sq.mp hq,abs_of_pos (mul_pos hl hε),le_abs_self (log κ*(t n-peak κ)),
    neg_le_abs (log κ*(t n-peak κ)),hl]

theorem fine_mesh {κ : ℝ} (hk : 1<κ) {t N : ℕ→ℝ} (hN : Tendsto N atTop atTop)
    (ht : ∀ᶠ i in atTop,t i∈Icc 0 1 ∧ |t i-peak κ|≤1/N i) :
    Tendsto (fun i=>N i*(exponent κ (peak κ)-exponent κ (t i))) atTop (𝓝 0) := by
  have hu : Tendsto (fun i=>κ*(log κ)^2/N i) atTop (𝓝 0) := hN.const_div_atTop _
  apply squeeze_zero' _ _ hu
  · filter_upwards [ht,hN.eventually_gt_atTop 0] with i hi hn
    exact mul_nonneg hn.le (gap_bounds hk hi.1.1).1
  · filter_upwards [ht,hN.eventually_gt_atTop 0] with i hi hn
    have H := mul_le_mul_of_nonneg_right ((le_div_iff₀ hn).mp hi.2)
      (abs_nonneg (t i-peak κ))
    have hh : (N i*(t i-peak κ))^2≤1 := by
      have h' := (le_div_iff₀ hn).mp hi.2
      rw [←abs_of_pos hn,←abs_mul] at h'
      nlinarith [sq_abs ((t i-peak κ)*N i),abs_nonneg ((t i-peak κ)*N i)]
    apply (le_div_iff₀ hn).mpr
    have h0 := mul_le_mul_of_nonneg_left (bounds_by_square hk hi.1).2 (sq_nonneg (N i))
    nlinarith only [h0,mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_lt_one.trans hk).le (sq_nonneg (log κ)))]

end
end MuonOutlier.Specht
