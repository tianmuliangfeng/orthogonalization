import MuonOutlier.BetaFixedConvergence
import MuonOutlier.BetaFixedRoot

/-! Stability of the exact upper-tail optimizer when the first multiplicity is fixed. -/
namespace MuonOutlier.BetaFixed
open Real ProbabilityTheory MeasureTheory Set Filter BetaCutoff
open scoped Topology ENNReal
noncomputable section

theorem scaled_balance_limit {a S x : ℝ} (ha : 0<a) (hx : 0<x) {b N s : ℕ→ℝ}
    (hb : Tendsto b atTop atTop) (hN : Tendsto N atTop atTop)
    (hfit : ∀ᶠ i in atTop, N i=2*(a+b i)) (hs : Tendsto (fun i=>N i*s i) atTop (𝓝 S)) :
    Tendsto (fun i=>N i*balance a (b i) (s i) (x/N i)) atTop (𝓝 (gammaBalance a S x)) := by
  have hscale : Tendsto (fun i=>N i/(2*b i)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x:=a)).div_atTop hb).add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hfit,hb.eventually_gt_atTop 0] with i hi hbi
    simp [hi]; field_simp [hbi.ne']
  have h0 := tail_limit ha hb hscale hN hx tendsto_const_nhds
  have h1 := tail_limit (by linarith : 0<a+1) hb hscale hN hx tendsto_const_nhds
  have H := (h1.const_mul (2*a)).sub (h0.mul hs)
  rw [gamma_balance_tail ha hx.le,gamma_first_set ha (by norm_num) measurableSet_Ici,show a/(1/2)=2*a by ring]
  apply H.congr'
  filter_upwards [hb.eventually_gt_atTop 0,hN.eventually_gt_atTop x,hfit] with i hbi hxi hi
  have hni := hx.trans hxi
  rw [balance_eq ha hbi ((div_lt_one hni).mpr hxi).le,beta_first_set ha hbi measurableSet_Ici]
  rw [hi]
  field_simp [(add_pos ha hbi).ne']

theorem cutoff_limit {a S t : ℝ} (ha : 0<a) (ht : t∈Ioo 0 S)
    (he : tailMean (gammaMeasure a (1/2)) t=S) {b N s q : ℕ→ℝ} (hb : Tendsto b atTop atTop)
    (hN : Tendsto N atTop atTop) (hfit : ∀ᶠ i in atTop, N i=2*(a+b i))
    (hs : Tendsto (fun i=>N i*s i) atTop (𝓝 S))
    (hq : ∀ᶠ i in atTop, s i<1 ∧ q i∈Ioo 0 (s i) ∧ tailMean (betaMeasure a (b i)) (q i)=s i) :
    Tendsto (fun i=>N i*q i) atTop (𝓝 t) := by
  have hzero : gammaBalance a S t=0 := by
    rw [gamma_balance_tail ha ht.1.le,sub_eq_zero,mul_comm]
    exact (div_eq_iff (gamma_tail_pos ha ht.1.le).ne').mp he
  have hroot : ∀ᶠ i in atTop, balance a (b i) (s i) (q i)=0 := by
    filter_upwards [hq,hb.eventually_gt_atTop 0] with i h hbi
    rw [balance_eq ha hbi (h.2.1.2.trans h.1).le,sub_eq_zero,mul_comm]
    exact (div_eq_iff (tail_mass ha hbi ⟨h.2.1.1.le,h.2.1.2.trans h.1⟩).ne').mp h.2.2
  apply tendsto_order.mpr
  constructor
  · intro L hL
    obtain ⟨x,hx₁,hx₂⟩ := exists_between (max_lt ht.1 hL)
    have hx := (le_max_left _ _).trans_lt hx₁
    have hxS := hx₂.trans ht.2
    have hneg := gamma_balance_strict ha (show x∈Icc 0 S from ⟨hx.le,hxS.le⟩) ⟨ht.1.le,ht.2.le⟩ hx₂
    rw [hzero] at hneg
    filter_upwards [(scaled_balance_limit ha hx hb hN hfit hs).eventually_lt_const hneg,
      hs.eventually_const_lt hxS,hN.eventually_gt_atTop 0,hb.eventually_gt_atTop 0,hq,hroot] with i h hxs hni hbi hqi hzi
    have hxmem : x/N i∈Icc 0 (s i) := ⟨(div_pos hx hni).le,((div_lt_iff₀ hni).mpr (by linarith)).le⟩
    have hstrict := balance_strict ha hbi hqi.1
    have hcomp : x/N i<q i := by
      by_contra! hn
      have hge := hstrict.monotoneOn ⟨hqi.2.1.1.le,hqi.2.1.2.le⟩ hxmem hn
      rw [hzi] at hge
      exact (not_lt.mpr (mul_nonneg hni.le hge)) h
    exact ((le_max_right _ _).trans_lt hx₁).trans ((div_lt_iff₀ hni).mp hcomp) |>.trans_le (le_of_eq (mul_comm ..))
  · intro U hU
    obtain ⟨x,hx₁,hx₂⟩ := exists_between (lt_min ht.2 hU)
    have hx := ht.1.trans hx₁
    have hxS := hx₂.trans_le (min_le_left _ _)
    have hpos := gamma_balance_strict ha ⟨ht.1.le,ht.2.le⟩ (show x∈Icc 0 S from ⟨hx.le,hxS.le⟩) hx₁
    rw [hzero] at hpos
    filter_upwards [(scaled_balance_limit ha hx hb hN hfit hs).eventually_const_lt hpos,
      hs.eventually_const_lt hxS,hN.eventually_gt_atTop 0,hb.eventually_gt_atTop 0,hq,hroot] with i h hxs hni hbi hqi hzi
    have hxmem : x/N i∈Icc 0 (s i) := ⟨(div_pos hx hni).le,((div_lt_iff₀ hni).mpr (by linarith)).le⟩
    have hstrict := balance_strict ha hbi hqi.1
    have hcomp : q i<x/N i := by
      by_contra! hn
      have hle := hstrict.monotoneOn hxmem ⟨hqi.2.1.1.le,hqi.2.1.2.le⟩ hn
      rw [hzi] at hle
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hni.le hle)) h
    rw [mul_comm]
    exact ((lt_div_iff₀ hni).mp hcomp).trans (hx₂.trans_le (min_le_right _ _))

end
end MuonOutlier.BetaFixed
