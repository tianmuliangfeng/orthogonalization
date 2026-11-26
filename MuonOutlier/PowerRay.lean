import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace MuonOutlier.PowerRay
open Real Set Filter
open scoped Topology
noncomputable section

def displacement (p B : ℝ) := (p*B) ^ (-(p-1)⁻¹)
def score (p B t : ℝ) := t-B*(max (t-1) 0)^p

theorem displacement_identity {p B : ℝ} (hp : 1<p) (hB : 0<B) :
    0<displacement p B ∧ B*(displacement p B)^p = displacement p B/p := by
  have hp0 : 0<p := by linarith
  have hd : 0<p-1 := by linarith
  let z := displacement p B
  have hz : 0<z := rpow_pos_of_pos (mul_pos hp0 hB) _
  have he : z^(p-1) = (p*B)⁻¹ := by
    change ((p*B)^(-(p-1)⁻¹))^(p-1)=_
    rw [←rpow_mul (mul_pos hp0 hB).le,neg_mul,inv_mul_cancel₀ hd.ne',rpow_neg_one]
  have he' : z^p=z*(p*B)⁻¹ := by
    calc z^p = z^((p-1)+1) := by rw [sub_add_cancel]
         _ = _ := by rw [rpow_add_one hz.ne',he,mul_comm]
  exact ⟨hz,by change B*z^p=z/p; rw [he']; field_simp⟩

theorem optimal (p B : ℝ) (hp : 1<p) (hB : 0<B) :
    let z := displacement p B
    score p B (1+z) = 1+(1-1/p)*z ∧
      ∀ t : ℝ, score p B t ≤ score p B (1+z) := by
  let z := displacement p B
  obtain ⟨hz,he⟩ := displacement_identity hp hB
  change 0<z at hz
  change B*z^p=z/p at he
  have hp0 : 0<p := by linarith
  have hbest : score p B (1+z)=1+(1-1/p)*z := by
    rw [score,add_sub_cancel_left,max_eq_left hz.le,he]
    ring
  refine ⟨hbest,?_⟩
  intro t
  rw [hbest,score]
  by_cases ht : 1≤t
  · let y := t-1
    have hy : 0≤y := sub_nonneg.mpr ht
    rw [max_eq_left hy]
    have htang := one_add_mul_self_le_rpow_one_add (s:=y/z-1)
      (by linarith [div_nonneg hy hz.le]) hp.le
    rw [add_sub_cancel] at htang
    have hb := mul_le_mul_of_nonneg_left htang (mul_nonneg hB.le (rpow_nonneg hz.le p))
    rw [div_rpow hy hz.le] at hb
    have heq : B*z^p*(y^p/z^p)=B*y^p := by field_simp [(rpow_pos_of_pos hz p).ne']
    rw [heq,he] at hb
    have hx : z/p*(1+p*(y/z-1))=z/p+y-z := by field_simp; ring
    rw [hx] at hb
    change t-B*y^p≤_
    dsimp [y] at hb ⊢
    linarith [show 1/p*z=z/p by ring]
  · rw [max_eq_right (sub_nonpos.mpr (not_le.mp ht).le),zero_rpow hp0.ne',mul_zero,sub_zero]
    have h := (one_div_le_one_div_of_le zero_lt_one hp.le)
    nlinarith [mul_nonneg (show 0≤1-1/p by linarith) hz.le]

theorem optimal_limit {p : ℝ} (hp : 1<p) {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) :
    Tendsto (fun n => score p (B n) (1+displacement p (B n))) atTop (𝓝 1) := by
  have hp0 : 0<p := by linarith
  have hz : Tendsto (fun n => displacement p (B n)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (inv_pos.mpr (by linarith : 0<p-1))).comp (hB.const_mul_atTop hp0)
  have H := (tendsto_const_nhds (x:=(1:ℝ))).add (hz.const_mul (1-1/p))
  apply (show Tendsto (fun n => 1+(1-1/p)*displacement p (B n)) atTop (𝓝 1) by simpa using H).congr'
  filter_upwards [hB.eventually_gt_atTop 0] with n hn
  exact (optimal p (B n) hp hn).1.symm

end
end MuonOutlier.PowerRay
