import MuonOutlier.RadialMoments

/-! Closed-form conditional tail probability and first radial moment in H. -/
namespace MuonOutlier.RadialMoments
open MeasureTheory ProbabilityTheory Set
open scoped Interval
noncomputable section

theorem clipped_integral (l h t : ℝ) (hlh : l ≤ h) (f : ℝ → ℝ) :
    (∫ r in l..h, (Ioi t).indicator f r) = ∫ r in min h (max l t)..h, f r := by
  rw [intervalIntegral.integral_of_le hlh,integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,
    intervalIntegral.integral_of_le (min_le_left _ _)]
  rcases le_total h (max l t) with he|he
  · rw [min_eq_left he,Ioc_eq_empty_of_le he,Ioc_self]
  · rw [min_eq_right he]

theorem uniform_conditional_tails (m d r : ℝ) (hd : 0<d) (hr : 0<r) :
    let l := m-d; let h := m+d; let v := min h (max l (1/r))
    let μ := uniformShell m d
    μ.real {x | 1 < x*r} = (h-v)/(h-l) ∧
      (∫ x in {x | 1 < x*r}, x ∂μ) = (h^2-v^2)/(2*(h-l)) := by
  dsimp only
  have he : {x : ℝ | 1<x*r} = Ioi (1/r) := Set.ext (fun _ => (div_lt_iff₀ hr).symm)
  let v := min (m+d) (max (m-d) (1/r))
  have hlh : m-d ≤ m+d := by linarith
  rw [he,←integral_indicator_one measurableSet_Ioi,
    ←integral_indicator (μ:=uniformShell m d) (f:=fun x:ℝ=>x) measurableSet_Ioi,
    integral_uniformShell m hd, integral_uniformShell m hd,
    clipped_integral _ _ _ hlh,clipped_integral _ _ _ hlh,integral_id]
  simp only [Pi.one_apply,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  constructor <;> ring

end
end MuonOutlier.RadialMoments
