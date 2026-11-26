import MuonOutlier.BetaStirling
import MuonOutlier.BetaRateShift

/-! Quantitative remainders in the separated two-block calculation. -/
namespace MuonOutlier.BetaStirling
open MeasureTheory ProbabilityTheory Real Filter MatchedMatrix
open scoped Topology Asymptotics
noncomputable section

/-- Sum Robbins' stepwise bound up to the limiting Stirling constant. -/
theorem log_stirling_bounds {n : ℕ} (hn : 0 < n) :
    0 ≤ log (Stirling.stirlingSeq n) - log π/2 ∧
    log (Stirling.stirlingSeq n) - log π/2 ≤ (1/12)/(n:ℝ) := by
  have hl := Real.log_le_log (sqrt_pos.mpr pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn.ne')
  rw [log_sqrt pi_pos.le] at hl
  refine ⟨sub_nonneg.mpr hl, ?_⟩
  let f (m : ℕ) := log (Stirling.stirlingSeq m) - (1/12)/(m:ℝ)
  have hstep (m : ℕ) (hm : 0 < m) : f m ≤ f (m+1) := by
    have hM : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have he : (1:ℝ)/(12*m*(m+1)) = (1/12)/m - (1/12)/(m+1) := by
      field_simp [hM.ne', (by positivity : (m:ℝ)+1 ≠ 0)]
      ring
    have h := Stirling.log_stirlingSeq_sdiff_le m
    rw [he] at h
    dsimp only [f]
    push_cast
    linarith
  have hall (m : ℕ) (hm : n ≤ m) : f n ≤ f m := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (hstep _ (hn.trans_le hm))
  have hlim := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (sqrt_pos.mpr pi_pos).ne').sub
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (1/12))
  rw [sub_zero, log_sqrt pi_pos.le] at hlim
  have h := ge_of_tendsto hlim (show ∀ᶠ m in atTop, f n ≤ f m from
    (eventually_ge_atTop n).mono hall)
  dsimp only [f] at h
  linarith

/-- Both integer and half-integer gamma shapes have a uniform logarithmic remainder. -/
theorem gamma_error_bounds {n : ℕ} (hn : 4 ≤ n) :
    0 ≤ error n ∧ error n ≤ 3/(n:ℝ) := by
  have hn' : 0 < n := by omega
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have hN4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hm := RadialMoments.gaussian_mean_bounds n hn'
  change 1-RadialMoments.squareVariance/(n:ℝ) ≤ meanRadius n ∧ meanRadius n ≤ 1 at hm
  rw [RadialMoments.squareVariance_eq_two] at hm
  have hsmall : (2:ℝ)/n ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
  have hhalf : 1/2 ≤ meanRadius n := by linarith [hm.1]
  have hpos : 0 < meanRadius n := by linarith
  have haux : 1 - (meanRadius n)⁻¹ = -(1-meanRadius n)/meanRadius n := by field_simp; ring
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  rw [haux,neg_div] at hlow
  have hquot : (1-meanRadius n)/meanRadius n ≤ 4/n := calc
    _ ≤ (2/(n:ℝ))/(1/2) := div_le_div₀ (by positivity) (by linarith [hm.1]) (by norm_num) hhalf
    _ = _ := by ring
  have hh := gamma_error_identity hn'
  obtain ⟨hs1,hs2⟩ := log_stirling_bounds hn'
  have hu := Real.log_nonpos hpos.le hm.2
  have hcomp : (1/12:ℝ)/n ≤ 2/n := by gcongr; norm_num
  have hfrac : 2 * (3/(n:ℝ)) = 2/n + 4/n := by ring
  constructor <;> linarith

/-- A pointwise multiplicative error, independent of the density evaluation point. -/
theorem beta_density_relative_error {k l : ℕ} (hk : 12 ≤ k) (hl : 12 ≤ l)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    |betaPDFReal ((k:ℝ)/2) ((l:ℝ)/2) t / densityApprox k l t - 1|
      ≤ 6 * (1/(k:ℝ) + 1/(l:ℝ)) := by
  have hk' : 0 < k := by omega
  have hl' : 0 < l := by omega
  have hK : (0:ℝ) < k := Nat.cast_pos.mpr hk'
  have hL : (0:ℝ) < l := Nat.cast_pos.mpr hl'
  obtain ⟨hks,hke⟩ := gamma_error_bounds (n:=k) (by omega)
  obtain ⟨hls,hle⟩ := gamma_error_bounds (n:=l) (by omega)
  obtain ⟨hns,hne⟩ := gamma_error_bounds (n:=k+l) (by omega)
  push_cast at hne
  have hnK : (3:ℝ)/((k:ℝ)+l) ≤ 3/k :=
    div_le_div_of_nonneg_left (by norm_num) hK (by linarith)
  have herr : |error (k+l)-error k-error l| ≤ 3*(1/(k:ℝ)+1/(l:ℝ)) := by
    rw [show 3*(1/(k:ℝ)+1/(l:ℝ)) = 3/k+3/l by ring,abs_le]
    constructor <;> linarith [show (0:ℝ) ≤ 3/l by positivity]
  have hbound : 3*(1/(k:ℝ)+1/(l:ℝ)) ≤ 1 := by
    have hk12 : (12:ℝ) ≤ k := by exact_mod_cast hk
    have hl12 : (12:ℝ) ≤ l := by exact_mod_cast hl
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<12) hk12,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<12) hl12]
  have heq : exp (error (k+l)-error k-error l) =
      betaPDFReal ((k:ℝ)/2) ((l:ℝ)/2) t / densityApprox k l t := by
    rw [← log_density_error hk' hl' ht,exp_sub,exp_log (density_pos hk' hl' ht),
      exp_log (betaPDFReal_pos ht.1 ht.2 (by positivity) (by positivity))]
  rw [← heq]
  linarith [Real.abs_exp_sub_one_le (herr.trans hbound)]

end
end MuonOutlier.BetaStirling

namespace MuonOutlier.BetaTail
open MeasureTheory ProbabilityTheory Filter Set Real BetaCutoff
noncomputable section

/-- The moving first-order shift evaluated at the target mass.  Uniformly
on a separated family, the error of the cutoff itself is of order n⁻². -/
theorem cutoff_first_order_bound {a b q s δ : ℝ} (ha : 1<a) (hb : 1<b)
    (hq : q∈Ioo 0 s) (hs : s≤1-δ) (hroot : tailMean (betaMeasure a b) q=s)
    (hδ : 0<δ) (hsep : 2*δ≤s-shape a b) (hwidth : 1/((a+b)*δ^2)≤δ) :
    |q - (s - scaleAt (shape a b) s / (a+b))|
      ≤ (lip δ + (1+1/δ^2)) / ((a+b)^2*δ^2) := by
  have hD : 0<a+b := add_pos (zero_lt_one.trans ha) (zero_lt_one.trans hb)
  have hθ : 0<shape a b := div_pos (zero_lt_one.trans ha) hD
  have hs1 : s<1 := by linarith
  have hloc := cutoff_location ha hb hq hs1 hroot hδ hsep hwidth
  have hgap : δ≤q-shape a b := by linarith
  obtain ⟨_,hu,he⟩ := tail_estimates ha hb (q:=q) ⟨hq.1,hq.2.trans hs1⟩ hδ hgap
  rw [hroot] at hu he
  have hd := scaleAt_diff hδ hθ.le hgap (show s∈Icc q 1 from ⟨hq.2.le,hs1.le⟩)
  have H : |(a+b)*(s-q) - scaleAt (shape a b) s| ≤
      (lip δ + (1+1/δ^2)) / ((a+b)*δ^2) := calc
    _ ≤ |(a+b)*(s-q)-scaleAt (shape a b) q| +
        |scaleAt (shape a b) q-scaleAt (shape a b) s| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add he (hd.trans (mul_le_mul_of_nonneg_left hu (by positivity)))).trans_eq
      (by ring)
  have hid : q-(s-scaleAt (shape a b) s/(a+b)) =
      -((a+b)*(s-q)-scaleAt (shape a b) s)/(a+b) := by
    field_simp [hD.ne']
    ring
  rw [hid,abs_div,abs_neg,abs_of_pos hD]
  exact (div_le_div_of_nonneg_right H hD.le).trans_eq (by rw [div_div]; congr 1; ring)

end
end MuonOutlier.BetaTail
