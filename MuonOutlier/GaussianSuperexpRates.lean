import MuonOutlier.GaussianSuperexpTails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Two scalar estimates when n⁻¹ log Bₙ diverges. -/
namespace MuonOutlier.GaussianSuperexp
open Real Filter
open scoped Topology
noncomputable section

def rate (B : ℕ → ℝ) (n : ℕ) := log (B n)/(n:ℝ)
def speed (B : ℕ → ℝ) (n : ℕ) := sqrt (2*rate B n)

theorem speed_tendsto {B : ℕ → ℝ} (hb : Tendsto (rate B) atTop atTop) :
    Tendsto (speed B) atTop atTop := Real.tendsto_sqrt_atTop.comp (hb.const_mul_atTop (by norm_num))

theorem speed_sq {B : ℕ → ℝ} (hb : Tendsto (rate B) atTop atTop) :
    ∀ᶠ n in atTop, speed B n ^2 = 2*rate B n :=
  (hb.eventually_ge_atTop 0).mono fun _ hn => Real.sq_sqrt (by positivity)

theorem exp_rate {B : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0<B n) :
    ∀ᶠ (n : ℕ) in atTop, exp ((n:ℝ)*rate B n) = B n := by
  filter_upwards [hp,eventually_gt_atTop (0:ℕ)] with n hn hpos
  unfold rate
  rw [show (n:ℝ)*(log (B n)/(n:ℝ)) = log (B n) by field_simp [Nat.cast_ne_zero.mpr hpos.ne'],exp_log hn]

/-- A unit interval at cT, with c<1, has enough mass after multiplication
by exp(T²/2); the normalizing constant is retained. -/
theorem interval_eventual {c : ℝ} (hc : 0<c) (hc1 : c<1) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ exp (T^2/2)*(normalConstant*exp (-(c*T+1)^2/2)) := by
  let A := (1-c^2)/2
  let H := c+|log normalConstant|+1
  have hA : 0<A := by unfold A; nlinarith [mul_pos (sub_pos.mpr hc1) (show 0<1+c by linarith)]
  have hH : 0 ≤ H := by unfold H; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (H/A)] with T hT hTL
  have hlin := (div_le_iff₀ hA).mp hTL
  have hh : H*T ≤ A*T^2 := by nlinarith [mul_le_mul_of_nonneg_right hlin (show 0≤T by linarith)]
  have hcst := mul_le_mul_of_nonneg_left hT (show 0 ≤ |log normalConstant|+1 by positivity)
  rw [← exp_log normalConstant_pos,← exp_add,← exp_add]
  apply Real.one_le_exp
  dsimp only [H,A] at hh
  nlinarith [le_abs_self (log normalConstant),neg_le_abs (log normalConstant)]

/-- Choose the threshold M₀ = v/speed for any v>1. The one-coordinate
event then pays a full unit of linear gain. -/
theorem eventual_gate {B : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0<B n)
    (hb : Tendsto (rate B) atTop atTop) (v : ℝ) (hv : 1<v) :
    ∀ᶠ (n : ℕ) in atTop, ∃ k : ℝ, 0≤k ∧ 0 ≤ k/sqrt n - 1/(v/speed B n) ∧
      1 ≤ B n*(k/sqrt n-1/(v/speed B n))*(normalConstant*exp (-(k+1)^2/2)) := by
  have hvpos : 0<v := by linarith
  let c := (1+1/v)/2
  have hv1 := (div_lt_one hvpos).mpr hv
  have hc : 0<c := by unfold c; positivity
  have hc1 : c<1 := by dsimp [c]; linarith
  have hgap : 0<c-1/v := by dsimp [c]; linarith
  have hs := speed_tendsto hb
  have ht : Tendsto (fun n : ℕ => sqrt n * speed B n) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hs
    filter_upwards [eventually_ge_atTop (1:ℕ),hs.eventually_ge_atTop 0] with n hn hsn
    exact le_mul_of_one_le_left hsn (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have hprice := (hs.const_mul_atTop hgap).eventually_ge_atTop 1
  filter_upwards [ht.eventually (interval_eventual hc hc1),hprice,exp_rate hp,speed_sq hb,
    hb.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),hp] with n he hq hex hsq hbn hn hB
  let s := speed B n
  let T := sqrt n * s
  let k := c*T
  have hspos : 0<s := Real.sqrt_pos.mpr (mul_pos (by norm_num) hbn)
  have hnpos : 0<sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have heq : T^2/2 = (n:ℝ)*rate B n := by
    dsimp only [T,s]
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),hsq]
    ring
  change 1 ≤ exp (T^2/2)*(normalConstant*exp (-(k+1)^2/2)) at he
  rw [heq,hex] at he
  have hgate : k/sqrt n - 1/(v/s) = (c-1/v)*s := by
    dsimp [k,T]
    field_simp [hnpos.ne',hspos.ne',hvpos.ne']
  refine ⟨k,mul_nonneg hc.le (mul_nonneg hnpos.le hspos.le),?_,?_⟩
  · change 0 ≤ k/sqrt n-1/(v/s)
    rw [hgate]
    exact mul_nonneg hgap.le hspos.le
  · change 1 ≤ B n*(k/sqrt n-1/(v/s))*_
    rw [hgate]
    calc
      _ ≤ B n*(normalConstant*exp (-(k+1)^2/2)) := he
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hq)
        (mul_nonneg normalConstant_pos.le (exp_pos _).le)

/-- The exponentially tilted remainder in the polar comparison after
scaling t=k/speed, with any fixed k<1. -/
theorem tilted_remainder {B : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0<B n)
    (hb : Tendsto (rate B) atTop atTop) {k lam u : ℝ} (hk : 0<k)
    (hlam : k^2/2<lam) :
    Tendsto (fun n : ℕ => B n*exp ((n:ℝ)*tiltCost u-lam*n/(k/speed B n)^2)) atTop (𝓝 0) := by
  let A := 2*lam/k^2-1
  have hA : 0<A := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ (sq_pos_of_pos hk),one_mul]
    linarith
  have hdiv : Tendsto (fun n : ℕ => A*rate B n - tiltCost u) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [(hb.const_mul_atTop hA).eventually_ge_atTop (M+tiltCost u)] with n hn
    linarith
  have hdiv' : Tendsto (fun n : ℕ => (n:ℝ)*(A*rate B n-tiltCost u)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hdiv
    filter_upwards [hdiv.eventually_ge_atTop 0,eventually_ge_atTop (1:ℕ)] with n h hn
    exact le_mul_of_one_le_left h (by exact_mod_cast hn)
  apply (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv')).congr'
  filter_upwards [exp_rate hp,speed_sq hb,(speed_tendsto hb).eventually_gt_atTop 0] with n hB hs hspos
  change exp (-((n:ℝ)*(A*rate B n-tiltCost u))) = B n*exp _
  rw [← hB,← Real.exp_add]
  congr 1
  unfold A
  rw [div_pow,div_div_eq_mul_div,hs]
  ring

end
end MuonOutlier.GaussianSuperexp

