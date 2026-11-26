import MuonOutlier.MatchedMatrixRadius
import MuonOutlier.TwoBlock
import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Stirling's approximation for integer and half-integer block shapes.
The duplication formula and the already established chi mean handle both
parities with the same remainder. -/
namespace MuonOutlier.BetaStirling
open MeasureTheory ProbabilityTheory Real Filter MatchedMatrix
open scoped Topology Asymptotics
noncomputable section

def logCore (N : ℝ) := (N/2)*(log N-log 2-1) + log 2 + log π/2 - log N/2
def error (n : ℕ) := log (Gamma ((n:ℝ)/2))-logCore n

theorem gamma_error_identity {n : ℕ} (hn : 0<n) :
    2*error n = log (Stirling.stirlingSeq n) - log π/2 - log (meanRadius n) := by
  let N := (n:ℝ)
  have hp : 0 < N := Nat.cast_pos.mpr hn
  have hh := half_pos hp
  have hπ := Real.pi_pos
  have htwo : (0:ℝ)<2 := by norm_num
  have hgp := Gamma_pos_of_pos hp
  have hg := Gamma_pos_of_pos hh
  have hg' := Gamma_pos_of_pos (add_pos hh (half_pos zero_lt_one))
  have hrad := meanRadius_gamma hn
  rw [show ((n:ℝ)+1)/2 = N/2+1/2 by dsimp [N];ring] at hrad
  have hlograd := congrArg log hrad
  change log (meanRadius n) = log (sqrt (2/N)*Gamma (N/2+1/2)/Gamma (N/2)) at hlograd
  rw [log_div (mul_pos (sqrt_pos.mpr (div_pos htwo hp)) hg').ne' hg.ne',
    log_mul (sqrt_pos.mpr (div_pos htwo hp)).ne' hg'.ne',
    log_sqrt (div_nonneg htwo.le hp.le),log_div htwo.ne' hp.ne'] at hlograd
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hh
  rw [show 2*(N/2)=N by ring] at hdup
  have hlogd := congrArg log hdup
  rw [log_mul hg.ne' hg'.ne',log_mul (mul_pos hgp (rpow_pos_of_pos htwo _)).ne' (sqrt_pos.mpr hπ).ne',
    log_mul hgp.ne' (rpow_pos_of_pos htwo _).ne',log_rpow htwo,log_sqrt hπ.le] at hlogd
  have hfac := Real.Gamma_nat_eq_factorial n
  rw [Real.Gamma_add_one hp.ne'] at hfac
  have hlogf := congrArg log hfac
  change log (N*Gamma N) = log (n.factorial:ℝ) at hlogf
  rw [log_mul hp.ne' hgp.ne'] at hlogf
  have hfpos : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hslog : log (Stirling.stirlingSeq n) = log (n.factorial:ℝ) -
      ((log 2 + log N)/2 + N*(log N-1)) := by
    unfold Stirling.stirlingSeq
    change log (_/(sqrt (2*N)*(N/exp 1)^n)) = _
    have hdn := div_pos hp (exp_pos 1)
    rw [log_div hfpos.ne' (mul_pos (sqrt_pos.mpr (mul_pos htwo hp)) (pow_pos hdn n)).ne',
      log_mul (sqrt_pos.mpr (mul_pos htwo hp)).ne' (pow_pos hdn n).ne',
      log_sqrt (mul_nonneg htwo.le hp.le), log_mul htwo.ne' hp.ne',Real.log_pow,
      log_div hp.ne' (exp_pos 1).ne',log_exp]
  unfold error logCore
  change 2*(log (Gamma (N/2)) - (N/2*(log N-log 2-1)+log 2+log π/2-log N/2)) = _
  linarith

theorem gamma_error_zero : Tendsto error atTop (𝓝 0) := by
  have hm : Tendsto meanRadius atTop (𝓝 1) := RadialMoments.gaussian_mean_tendsto
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.log (sqrt_pos.mpr pi_pos).ne'
  have hr := hm.log (by norm_num : (1:ℝ) ≠ 0)
  have hh := ((hs.sub_const (log π/2)).sub hr).div_const 2
  rw [log_sqrt pi_pos.le,log_one] at hh
  convert! hh.congr' (f₂:=error) (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    linarith [gamma_error_identity hn]) using 1
  ring_nf

def densityApprox (k l : ℕ) (t : ℝ) : ℝ :=
  let N : ℝ := (k:ℝ)+l
  let θ := (k:ℝ)/N
  sqrt (N*θ*(1-θ))/(2*sqrt π*t*(1-t)) * exp (-N*TwoBlock.rate θ t)

theorem density_pos {k l : ℕ} (hk : 0<k) (hl : 0<l) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < densityApprox k l t := by
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hL : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hN := add_pos hK hL
  have hθ := div_pos hK hN
  have hθ' : (k:ℝ)/((k:ℝ)+l)<1 := (div_lt_one hN).mpr (by linarith)
  exact mul_pos (div_pos (sqrt_pos.mpr (mul_pos (mul_pos hN hθ) (sub_pos.mpr hθ')))
    (mul_pos (mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr pi_pos)) ht.1) (sub_pos.mpr ht.2))) (exp_pos _)

theorem log_density_error {k l : ℕ} (hk : 0<k) (hl : 0<l) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    log (betaPDFReal ((k:ℝ)/2) ((l:ℝ)/2) t) - log (densityApprox k l t)
      = error (k+l)-error k-error l := by
  let K : ℝ := k
  let L : ℝ := l
  let N := K+L
  let θ := K/N
  have hK : 0<K := Nat.cast_pos.mpr hk
  have hL : 0<L := Nat.cast_pos.mpr hl
  have hN : 0<N := add_pos hK hL
  have hθ : 0<θ := div_pos hK hN
  have hθid : 1-θ=L/N := by unfold θ; field_simp [hN.ne']; unfold N; ring
  have hθ' : 0<1-θ := hθid ▸ div_pos hL hN
  have ht' := sub_pos.mpr ht.2
  have hβ := beta_pos (half_pos hK) (half_pos hL)
  have hga := Gamma_pos_of_pos (half_pos hK)
  have hgb := Gamma_pos_of_pos (half_pos hL)
  have hgn := Gamma_pos_of_pos (half_pos hN)
  have hs : K/2+L/2 = N/2 := by unfold N;ring
  have he : log (betaPDFReal (K/2) (L/2) t) =
      log (Gamma (N/2))-log (Gamma (K/2))-log (Gamma (L/2))+
        (K/2-1)*log t+(L/2-1)*log (1-t) := by
    unfold betaPDFReal
    rw [ite_eq_left (show 0<t ∧ t<1 from ht),log_mul (mul_pos (one_div_pos.mpr hβ) (rpow_pos_of_pos ht.1 _)).ne' (rpow_pos_of_pos ht' _).ne',
      log_mul (one_div_pos.mpr hβ).ne' (rpow_pos_of_pos ht.1 _).ne',log_div one_ne_zero hβ.ne',log_one,
      log_rpow ht.1,log_rpow ht',beta,hs,log_div (mul_pos hga hgb).ne' hgn.ne',log_mul hga.ne' hgb.ne']
    ring
  have hden := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sqrt_pos.mpr pi_pos)) ht.1) ht'
  have hnum := mul_pos (mul_pos hN hθ) hθ'
  have he' : log (densityApprox k l t) =
      (log N+log θ+log (1-θ))/2 - (log 2+log π/2+log t+log (1-t))
        -N*TwoBlock.rate θ t := by
    change log (sqrt (N*θ*(1-θ))/(2*sqrt π*t*(1-t))*exp (-N*TwoBlock.rate θ t)) = _
    rw [log_mul (div_pos (sqrt_pos.mpr hnum) hden).ne' (exp_pos _).ne',log_exp,
      log_div (sqrt_pos.mpr hnum).ne' hden.ne',log_sqrt hnum.le,
      log_mul (mul_pos hN hθ).ne' hθ'.ne',log_mul hN.ne' hθ.ne',
      log_mul (mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr pi_pos)) ht.1).ne' ht'.ne',
      log_mul (mul_pos (by norm_num) (sqrt_pos.mpr pi_pos)).ne' ht.1.ne',
      log_mul (by norm_num : (2:ℝ)≠0) (sqrt_pos.mpr pi_pos).ne',log_sqrt pi_pos.le]
    ring
  change log (betaPDFReal (K/2) (L/2) t)-log (densityApprox k l t) = _
  rw [he,he',TwoBlock.rate,hθid]
  have hlogθ : log θ = log K-log N := log_div hK.ne' hN.ne'
  rw [hlogθ,log_div hL.ne' hN.ne']
  unfold error logCore
  push_cast
  change _ = log (Gamma (N/2))-(N/2*(log N-log 2-1)+log 2+log π/2-log N/2) -
    (log (Gamma (K/2))-(K/2*(log K-log 2-1)+log 2+log π/2-log K/2)) -
    (log (Gamma (L/2))-(L/2*(log L-log 2-1)+log 2+log π/2-log L/2))
  dsimp only [θ]
  field_simp [hN.ne']
  dsimp only [N]
  ring

theorem beta_density_equivalent {k l : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ᶠ n in atTop, t n ∈ Set.Ioo 0 1) :
    (fun n => betaPDFReal ((k n:ℝ)/2) ((l n:ℝ)/2) (t n)) ~[atTop]
      fun n => densityApprox (k n) (l n) (t n) := by
  have hsum : Tendsto (fun n => k n+l n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hk
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (((gamma_error_zero.comp hsum).sub (gamma_error_zero.comp hk)).sub (gamma_error_zero.comp hl))
  simp only [sub_zero,exp_zero] at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply h.congr'
  filter_upwards [hk.eventually_gt_atTop 0,hl.eventually_gt_atTop 0,ht] with n hkn hln ht'
  change exp (error (k n + l n)-error (k n)-error (l n)) = _ / _
  rw [← log_density_error hkn hln ht',exp_sub,exp_log (density_pos hkn hln ht'),
    exp_log (betaPDFReal_pos ht'.1 ht'.2 (by positivity) (by positivity))]

end
end MuonOutlier.BetaStirling
