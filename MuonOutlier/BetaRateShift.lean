import MuonOutlier.BetaTailBounds
import MuonOutlier.TwoBlock

/-! Uniform control of the moving beta cutoff and the unit shift in its exponent. -/
namespace MuonOutlier.BetaTail
open MeasureTheory ProbabilityTheory Filter Set Real BetaCutoff
open scoped ENNReal Topology
noncomputable section

theorem cutoff_location {a b q s δ : ℝ} (ha : 1<a) (hb : 1<b) (hq : q∈Ioo 0 s)
    (hs : s<1) (hroot : tailMean (betaMeasure a b) q=s) (hδ : 0<δ)
    (hsep : 2*δ≤s-shape a b) (hwidth : 1/((a+b)*δ^2) ≤ δ) :
    s-δ≤q := by
  let θ := shape a b
  have ha' := zero_lt_one.trans ha
  have hb' := zero_lt_one.trans hb
  have hθ : 0<θ := div_pos ha' (add_pos ha' hb')
  have ht : s-δ∈Ioo 0 1 := ⟨by linarith,by linarith⟩
  have hh := (tail_estimates ha hb ht hδ (by linarith)).2.1
  have hcut (t:ℝ) (ht':t∈Ioo 0 1) : balance a b s t =
      (betaMeasure a b).real (Ici t)*(tailMean (betaMeasure a b) t-s) := by
    rw [balance_eq ha' hb' ht'.2.le,tailMean,mul_sub]
    field_simp [(tail_mass ha' hb' ⟨ht'.1.le,ht'.2⟩).ne']
  have ht' := hcut (s-δ) ht
  have hq' := hcut q ⟨hq.1,hq.2.trans hs⟩
  rw [hroot,sub_self,mul_zero] at hq'
  by_contra! h
  have hlt := balance_strict ha' hb' hs (show q∈Icc 0 s from ⟨hq.1.le,hq.2.le⟩)
    (show s-δ∈Icc 0 s from ⟨ht.1.le,by linarith⟩) h
  rw [hq',ht'] at hlt
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (measureReal_nonneg) (by linarith : tailMean (betaMeasure a b) (s-δ)-s≤0))) hlt

def scaleAt (θ x : ℝ) := x*(1-x)/(x-θ)

theorem scaleAt_diff {θ q x δ : ℝ} (hδ : 0<δ) (hθ : 0≤θ) (hsep : δ≤q-θ) (hx : x∈Icc q 1) :
    |scaleAt θ q-scaleAt θ x| ≤ (1+1/δ^2)*(x-q) := by
  have h1 : 0<q-θ := hδ.trans_le hsep
  have h2 : 0<x-θ := h1.trans_le (by linarith [hx.1])
  have hθ1 : θ≤1 := by linarith [hx.1,hx.2]
  have hB : 0≤θ*(1-θ) := mul_nonneg hθ (sub_nonneg.mpr hθ1)
  have hA : θ*(1-θ)≤1 := (mul_le_of_le_one_left (sub_nonneg.mpr hθ1) hθ1).trans (by linarith)
  have hfac : scaleAt θ q-scaleAt θ x=(1+θ*(1-θ)/((q-θ)*(x-θ)))*(x-q) := by
    unfold scaleAt; field_simp [h1.ne',h2.ne']; ring
  have hle : θ*(1-θ)/((q-θ)*(x-θ))≤1/δ^2 := by
    apply div_le_div₀ zero_le_one hA (sq_pos_of_pos hδ)
    rw [sq]; gcongr; linarith [hx.1]
  rw [hfac,abs_of_nonneg (mul_nonneg (add_nonneg zero_le_one (div_nonneg hB (mul_nonneg h1.le h2.le)))
    (sub_nonneg.mpr hx.1))]
  exact mul_le_mul_of_nonneg_right (add_le_add_right hle _) (sub_nonneg.mpr hx.1)

def rateConstant (δ : ℝ) := (lip δ+(1+1/δ^2))/δ^4

/-- A finite version of n(I(s)-I(q))→1, valid uniformly on the separated
parameter range. Here n=2(a+b). -/
theorem exponent_error {a b q s δ : ℝ} (ha : 1<a) (hb : 1<b) (hq : q∈Ioo 0 s)
    (hs : s≤1-δ) (hroot : tailMean (betaMeasure a b) q=s) (hδ : 0<δ)
    (hsep : 2*δ≤s-shape a b) (hwidth : 1/((a+b)*δ^2)≤δ) :
    |2*(a+b)*(TwoBlock.rate (shape a b) s-TwoBlock.rate (shape a b) q)-1|
      ≤ rateConstant δ/(a+b) := by
  let θ := shape a b
  let D := a+b
  have hD : 0<D := add_pos (zero_lt_one.trans ha) (zero_lt_one.trans hb)
  have hθ : 0<θ := div_pos (zero_lt_one.trans ha) hD
  have hs1 : s<1 := by linarith
  have hloc := cutoff_location ha hb hq hs1 hroot hδ hsep hwidth
  have hgap : δ≤q-θ := by linarith
  have hδq : δ≤q := by linarith
  obtain ⟨_,hu,he⟩ := tail_estimates ha hb (q:=q) ⟨hq.1,hq.2.trans hs1⟩ hδ hgap
  rw [hroot] at hu he
  have Hc : ContinuousOn (TwoBlock.rate θ) (Icc q s) := fun x hx =>
    (TwoBlock.rate_derivative (θ:=θ) ⟨hq.1.trans_le hx.1,hx.2.trans_lt hs1⟩).continuousAt.continuousWithinAt
  obtain ⟨x,hx,Hx⟩ := exists_hasDerivAt_eq_slope (TwoBlock.rate θ) (fun y=>(y-θ)/(2*y*(1-y))) hq.2 Hc
    (fun y hy => TwoBlock.rate_derivative ⟨hq.1.trans hy.1,hy.2.trans hs1⟩)
  have hx1 : x∈Icc q 1 := ⟨hx.1.le,(hx.2.trans hs1).le⟩
  have hx2 : 0<x-θ := by linarith [hx.1]
  have hden : δ^2≤scaleAt θ x := by
    unfold scaleAt
    rw [le_div_iff₀ hx2]
    calc
      _ ≤ δ^2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith [hx1.2])
      _ ≤ x*(1-x) := by rw [sq]; gcongr <;> linarith [hx.1,hx.2]
  have hdenpos : 0<scaleAt θ x := (sq_pos_of_pos hδ).trans_le hden
  have hex : 2*D*(TwoBlock.rate θ s-TwoBlock.rate θ q)-1 =
      (D*(s-q)-scaleAt θ x)/scaleAt θ x := by
    have hh := (eq_div_iff (sub_pos.mpr hq.2).ne').mp Hx
    rw [← hh]
    unfold scaleAt
    field_simp [hx2.ne',(hq.1.trans hx.1).ne',(sub_pos.mpr (hx.2.trans hs1)).ne']
  have hL := scaleAt_diff hδ hθ.le hgap hx1
  have hL' : |scaleAt θ q-scaleAt θ x| ≤ (1+1/δ^2)*(1/(D*δ^2)) := by
    apply hL.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sub_le_sub_right hx.2.le _).trans hu
  change |2*D*(TwoBlock.rate θ s-TwoBlock.rate θ q)-1| ≤ rateConstant δ/D
  rw [hex,abs_div,abs_of_pos hdenpos]
  have htop : |D*(s-q)-scaleAt θ x| ≤ (lip δ+(1+1/δ^2))/(D*δ^2) := calc
    _ ≤ |D*(s-q)-scaleAt θ q|+|scaleAt θ q-scaleAt θ x| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add he hL').trans_eq (by dsimp only [D]; ring)
  calc
    _ ≤ ((lip δ+(1+1/δ^2))/(D*δ^2))/δ^2 := by
      apply div_le_div₀ _ htop (sq_pos_of_pos hδ) hden
      unfold lip; positivity
    _ = _ := by unfold rateConstant; ring

end
end MuonOutlier.BetaTail

