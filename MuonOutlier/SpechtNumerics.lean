import MuonOutlier.SpechtExponent
import MuonOutlier.TwoBlock
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! Rational interval certificates for the analytic numerical examples of B.4 and H. -/
namespace MuonOutlier.Specht
open Real Set
noncomputable section

private theorem enclosed_log (y L U : ℝ) (n : ℕ) (hy : |1-y|<1)
    (hl : L < -(∑ i ∈ Finset.range n,(1-y)^(i+1)/((i:ℝ)+1)) -
      |1-y|^(n+1)/(1-|1-y|))
    (hu : -(∑ i ∈ Finset.range n,(1-y)^(i+1)/((i:ℝ)+1)) +
      |1-y|^(n+1)/(1-|1-y|) < U) : L < log y ∧ log y < U := by
  have hh := abs_le.mp (abs_log_sub_add_sum_range_le hy n)
  rw [sub_sub_cancel] at hh
  constructor <;> linarith [hh.1,hh.2]

private theorem log_constant_two_interval :
    0.0596599 < log (constant 2) ∧ log (constant 2) < 0.0596603 := by
  have hl := enclosed_log 0.69314718 (-0.3665130) (-0.3665128) 14
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hu := enclosed_log 0.69314719 (-0.3665130) (-0.3665128) 14
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hL := log_le_log (by norm_num : 0<(0.69314718:ℝ)) (show 0.69314718≤log 2 by linarith [log_two_gt_d9])
  have hU := log_le_log (log_pos (by norm_num : (1:ℝ)<2)) (show log 2≤0.69314719 by linarith [log_two_lt_d9])
  have he : log (constant 2) = log 2 - 1 - log (log 2) := by
    unfold constant
    norm_num only [show (2:ℝ)-1=1 by norm_num,inv_one,rpow_one]
    rw [log_mul (by positivity) (by norm_num),log_div one_ne_zero (by positivity),
      log_mul (exp_pos 1).ne' (log_pos (by norm_num : (1:ℝ)<2)).ne',log_exp,log_one]
    ring
  rw [he]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,hl.1,hu.2]

private theorem log_rescale {v : ℝ} (hv : 0<v) (j : ℕ) :
    log v = (j:ℝ)*log 2 + log (v/(2:ℝ)^j) := by
  rw [log_div hv.ne' (by positivity),log_pow]
  ring

private theorem log_cost_intervals :
    (10.8197 < log 50000 ∧ log 50000 < 10.8199) ∧
    12.2307 < log 205000 ∧ log 205500 < 12.234 := by
  have h100 := enclosed_log (50000/2^16) (-0.27058) (-0.27057) 9
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h410 := enclosed_log (205000/2^18) (-0.24589) (-0.24587) 9
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h411 := enclosed_log (205500/2^18) (-0.24346) (-0.24343) 9
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [log_rescale (by norm_num : (0:ℝ)<50000) 16,log_rescale (by norm_num : (0:ℝ)<205000) 18,
    log_rescale (by norm_num : (0:ℝ)<205500) 18]
  norm_num only [Nat.cast_ofNat]
  obtain ⟨hl100,hu100⟩ := h100
  constructor
  · constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]
  · constructor <;> linarith [h410.1,h411.2,log_two_gt_d9,log_two_lt_d9]

/-- Both printed three-decimal values lie strictly inside their nearest-rounding cells. -/
theorem width_100_rounding :
    |(100:ℝ)/2*log (constant 2) - 2.983| < 0.0005 ∧
    |log (500*100) - 10.820| < 0.0005 := by
  obtain ⟨hl,hu⟩ := log_constant_two_interval
  obtain ⟨⟨hl',hu'⟩,_,_⟩ := log_cost_intervals
  norm_num only [show (500:ℝ)*100=50000 by norm_num]
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- Width 411 is the first positive integer at which the analytic leading
term strictly exceeds the additive logarithmic bound. -/
theorem first_leading_width :
    IsLeast {n : ℕ | 0<n ∧ log (500*(n:ℝ)) < (n:ℝ)/2*log (constant 2)} 411 := by
  obtain ⟨hl,hu⟩ := log_constant_two_interval
  obtain ⟨_,h410,h411⟩ := log_cost_intervals
  constructor
  · constructor
    · decide
    · norm_num only [Nat.cast_ofNat,show (500:ℝ)*411=205500 by norm_num]
      linarith
  · intro n hn
    by_contra! h
    have hpos : (0:ℝ)<n := Nat.cast_pos.mpr hn.1
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n from hn.1)
    have hn410 : (n:ℝ)≤410 := by exact_mod_cast (show n≤410 by omega)
    have hb := log_div_self_antitoneOn
      (show 500*(n:ℝ) ∈ Ici (exp 1) by change exp 1 ≤ _;linarith [exp_one_lt_d9])
      (show (205000:ℝ) ∈ Ici (exp 1) by change exp 1 ≤ _;linarith [exp_one_lt_d9])
      (show 500*(n:ℝ)≤205000 by linarith)
    change log 205000/205000 ≤ log (500*(n:ℝ))/(500*(n:ℝ)) at hb
    have hf : log (constant 2)/1000 < log 205000/205000 := by linarith
    have hc := (lt_div_iff₀ (show 0<500*(n:ℝ) by positivity)).mp (hf.trans_le hb)
    have hrev := hn.2
    change log (500*(n:ℝ)) < _ at hrev
    linarith only [hc,hrev]

/-- The exact transition in the equal-multiplicity, 2:1 singular-value example. -/
theorem equal_block_rate :
    TwoBlock.rate (1/2) (2/3) = log (9/8)/4 := by
  rw [TwoBlock.rate_eq (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num,show (1:ℝ)-2/3=1/3 by norm_num,
    show ((1:ℝ)/2)/(2/3)=3/4 by norm_num,show ((1:ℝ)/2)/(1/3)=3/2 by norm_num]
  have hh := Real.log_mul (by norm_num : (3/4:ℝ)≠0) (by norm_num : (3/2:ℝ)≠0)
  rw [show (3/4:ℝ)*(3/2)=9/8 by norm_num] at hh
  linarith

/-- Nearest-decimal enclosure for the analytic rate quoted in Appendix H. -/
theorem equal_block_rate_rounding : |TwoBlock.rate (1/2) (2/3) - 0.02945| < 0.000005 := by
  have hh := enclosed_log (8/9) (-0.117784) (-0.117782) 8
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hlog : log (9/8) = -log (8/9) := by rw [←log_inv];congr 1;norm_num
  rw [equal_block_rate,hlog,abs_lt]
  constructor <;> linarith [hh.1,hh.2]

/-- The slope at n=1024 and b=0.06 lies in the rounding cell for 4.8×10²⁶. -/
theorem gaussian_example_slope :
    4.75*10^(26:ℕ) < exp (1024*0.06) ∧ exp (1024*0.06) < 4.85*10^(26:ℕ) := by
  have hl := enclosed_log ((4.75*10^26)/2^89) (-0.266) (-0.264) 6
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hu := enclosed_log ((4.85*10^26)/2^89) (-0.245) (-0.243) 6
    (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [←log_lt_iff_lt_exp (by norm_num),←lt_log_iff_exp_lt (by norm_num),
    log_rescale (v:=4.75*10^26) (by norm_num) 89,log_rescale (v:=4.85*10^26) (by norm_num) 89]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,hl.2,hu.1]

end
end MuonOutlier.Specht
