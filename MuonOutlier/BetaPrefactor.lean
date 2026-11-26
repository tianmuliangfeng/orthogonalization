import MuonOutlier.BetaRateShift
import MuonOutlier.BetaMatrixThreshold
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Combination of the exact cutoff with the varying-parameter density scale. -/
namespace MuonOutlier.BetaTail
open MeasureTheory ProbabilityTheory Filter Set Real BetaCutoff Asymptotics
open scoped ENNReal Topology
noncomputable section

def densityScale (N θ t : ℝ) := sqrt (N*θ*(1-θ))/(2*sqrt π*t*(1-t))*exp (-N*TwoBlock.rate θ t)

def prefactor (N θ s : ℝ) := (s-θ)*sqrt (π*N)/(exp 1*sqrt (θ*(1-θ)))*exp (N*TwoBlock.rate θ s)

theorem inverse_tail_ratio {a b q s : ℝ} (ha : 1<a) (hb : 1<b) (hq : q∈Ioo 0 1)
    (hs : shape a b<s) (hroot : tailMean (betaMeasure a b) q=s) :
    let N := 2*(a+b)
    let θ := shape a b
    (((betaMeasure a b).real (Ici q))⁻¹/prefactor N θ s) =
      (densityScale N θ q/betaPDFReal a b q)*exp (1-N*(TwoBlock.rate θ s-TwoBlock.rate θ q)) := by
  let N := 2*(a+b)
  let θ := shape a b
  let T := (betaMeasure a b).real (Ici q)
  let pdf := betaPDFReal a b q
  let u := TwoBlock.rate θ s
  let v := TwoBlock.rate θ q
  have ha' := zero_lt_one.trans ha
  have hb' := zero_lt_one.trans hb
  have hN : 0<N := mul_pos (by norm_num) (add_pos ha' hb')
  have hθ : 0<θ := div_pos ha' (add_pos ha' hb')
  have hθ' : θ<1 := (div_lt_one (add_pos ha' hb')).mpr (by linarith)
  have hT : 0<T := tail_mass ha' hb' ⟨hq.1.le,hq.2⟩
  have hsg : s-θ ≠ 0 := (sub_pos.mpr hs).ne'
  have hp : 0<pdf := betaPDFReal_pos hq.1 hq.2 ha' hb'
  have hf := cutoff_tail_identity ha hb hq hroot
  have hti : T⁻¹ = (N/2)*(s-θ)/(q*(1-q)*pdf) := by
    change (a+b)*(s-θ)*T=q*(1-q)*pdf at hf
    dsimp only [N]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),← hf]
    field_simp [hT.ne',(add_pos ha' hb').ne',hsg]
  change T⁻¹ / ((s-θ)*sqrt (π*N)/(exp 1*sqrt (θ*(1-θ)))*exp (N*u)) =
    (sqrt (N*θ*(1-θ))/(2*sqrt π*q*(1-q))*exp (-N*v)/pdf)*exp (1-N*(u-v))
  rw [hti,Real.sqrt_mul Real.pi_pos.le,mul_assoc N θ,Real.sqrt_mul hN.le]
  have hex : exp (1-N*(u-v))= exp 1*exp (N*v)/exp (N*u) := by
    rw [← Real.exp_add,← Real.exp_sub]; congr 1; ring
  rw [hex,neg_mul,Real.exp_neg]
  field_simp [(Real.sqrt_pos.mpr hN).ne',(Real.sqrt_pos.mpr (mul_pos hθ (sub_pos.mpr hθ'))).ne',
    (exp_pos _).ne',(sqrt_pos.mpr pi_pos).ne',hq.1.ne',(sub_pos.mpr hq.2).ne',hp.ne',hsg]
  rw [Real.sq_sqrt hN.le]

theorem exponent_tendsto {a b q s : ℕ→ℝ} (hD : Tendsto (fun n=>a n+b n) atTop atTop)
    (ha : ∀ᶠ n in atTop,1<a n) (hb : ∀ᶠ n in atTop,1<b n) {δ:ℝ} (hδ : 0<δ)
    (hsep : ∀ᶠ n in atTop, 2*δ≤s n-shape (a n) (b n) ∧ s n≤1-δ)
    (hroot : ∀ᶠ n in atTop,q n∈Ioo 0 (s n) ∧ tailMean (betaMeasure (a n) (b n)) (q n)=s n) :
    Tendsto (fun n => 2*(a n+b n)*(TwoBlock.rate (shape (a n) (b n)) (s n)-
      TwoBlock.rate (shape (a n) (b n)) (q n))) atTop (𝓝 1) := by
  have hw : Tendsto (fun n => 1/((a n+b n)*δ^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp (hD.atTop_mul_const (sq_pos_of_pos hδ))
  have hsmall : Tendsto (fun n => rateConstant δ/(a n+b n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hD).const_mul (rateConstant δ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hw.eventually_lt_const hδ,hsmall.eventually_lt_const hε,ha,hb,hsep,hroot] with n hn hn' ha' hb' hs hq
  rw [Real.dist_eq]
  exact (exponent_error ha' hb' hq.1 hs.2 hq.2 hδ hs.1 hn.le).trans_lt hn'

/-- The moving-cutoff tail prefactor follows from the density equivalent at
that cutoff and the uniform order-one shift of its exponent. -/
theorem inverse_tail_equivalent {a b q s : ℕ→ℝ}
    (hD : Tendsto (fun n=>a n+b n) atTop atTop)
    (ha : ∀ᶠ n in atTop,1<a n) (hb : ∀ᶠ n in atTop,1<b n) {δ:ℝ} (hδ : 0<δ)
    (hsep : ∀ᶠ n in atTop, 2*δ≤s n-shape (a n) (b n) ∧ s n≤1-δ)
    (hroot : ∀ᶠ n in atTop,q n∈Ioo 0 (s n) ∧ tailMean (betaMeasure (a n) (b n)) (q n)=s n)
    (hdensity : (fun n=>betaPDFReal (a n) (b n) (q n)) ~[atTop]
      fun n=>densityScale (2*(a n+b n)) (shape (a n) (b n)) (q n)) :
    (fun n => ((betaMeasure (a n) (b n)).real (Ici (q n)))⁻¹) ~[atTop]
      fun n=>prefactor (2*(a n+b n)) (shape (a n) (b n)) (s n) := by
  have hx := exponent_tendsto hD ha hb hδ hsep hroot
  have hn : ∀ᶠ n in atTop,betaPDFReal (a n) (b n) (q n)≠0 := by
    filter_upwards [ha,hb,hsep,hroot] with n h1 h2 h3 h4
    exact (betaPDFReal_pos h4.1.1 (h4.1.2.trans (by linarith [h3.2])) (zero_lt_one.trans h1) (zero_lt_one.trans h2)).ne'
  have hrate := (isEquivalent_iff_tendsto_one hn).mp hdensity.symm
  have hshift := Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x:= (1:ℝ))).sub hx)
  apply isEquivalent_of_tendsto_one
  have hprod := hrate.mul (show Tendsto _ atTop (𝓝 1) by simpa only [sub_self, exp_zero] using hshift)
  rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [ha,hb,hsep,hroot] with n h1 h2 h3 h4
  exact (inverse_tail_ratio h1 h2 ⟨h4.1.1,h4.1.2.trans (by linarith [h3.2])⟩ (show shape (a n) (b n)<s n by linarith [h3.1]) h4.2).symm

end
end MuonOutlier.BetaTail

