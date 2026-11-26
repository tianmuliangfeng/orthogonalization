import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two-coordinate minimization in Corollary E.2. All sets below
use the open simplex, so Lean's total real logarithm at zero never
changes a feasible point. -/
namespace MuonOutlier.TwoBlock
open Set

noncomputable def rate (θ t : ℝ) : ℝ :=
  (θ * (Real.log θ - Real.log t) +
    (1-θ) * (Real.log (1-θ) - Real.log (1-t))) / 2

noncomputable def dual (s t : ℝ) : ℝ := s^2/t + (1-s)^2/(1-t)

theorem rate_eq {θ t : ℝ} (hθ : θ ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    rate θ t = (θ * Real.log (θ/t) + (1-θ) * Real.log ((1-θ)/(1-t))) / 2 := by
  rw [Real.log_div hθ.1.ne' ht.1.ne', Real.log_div (sub_ne_zero.mpr hθ.2.ne') (sub_ne_zero.mpr ht.2.ne')]
  rfl

theorem rate_derivative {θ t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (rate θ) ((t-θ)/(2*t*(1-t))) t := by
  have hl := ((hasDerivAt_const t (Real.log θ)).sub (Real.hasDerivAt_log ht.1.ne')).const_mul θ
  have hc := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log (sub_ne_zero.mpr ht.2.ne')
  have hr := ((hasDerivAt_const t (Real.log (1-θ))).sub hc).const_mul (1-θ)
  have hd := (hl.add hr).div_const 2
  convert hd using 1 <;> first | rfl | (dsimp; field_simp [ht.1.ne', sub_ne_zero.mpr ht.2.ne']; ring)

theorem rate_strict {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    StrictMonoOn (rate θ) (Ico θ 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro t ht
    exact (rate_derivative (θ := θ) ⟨hθ.1.trans_le ht.1, ht.2⟩).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    rw [(rate_derivative (θ := θ) ⟨hθ.1.trans ht.1, ht.2⟩).deriv]
    exact div_pos (sub_pos.mpr ht.1) (mul_pos (mul_pos (by norm_num) (hθ.1.trans ht.1)) (sub_pos.mpr ht.2))

theorem dual_derivative {s t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (dual s) (((1-s)/(1-t))^2-(s/t)^2) t := by
  have hd := (((hasDerivAt_const t (s^2)).div (hasDerivAt_id t) ht.1.ne').add
    ((hasDerivAt_const t ((1-s)^2)).div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
      (sub_ne_zero.mpr ht.2.ne')))
  convert hd using 1 <;> first | rfl | (dsimp; field_simp [ht.1.ne', sub_ne_zero.mpr ht.2.ne']; ring)

theorem dual_antitone {s : ℝ} (hs : s ∈ Ioo 0 1) : AntitoneOn (dual s) (Ioc 0 s) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · intro t ht
    exact (dual_derivative (s := s) ⟨ht.1, ht.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    exact (dual_derivative (s := s) ⟨ht.1, ht.2.trans hs.2⟩).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    have h1 := sub_pos.mpr (ht.2.trans hs.2)
    rw [(dual_derivative (s := s) ⟨ht.1, ht.2.trans hs.2⟩).deriv]
    have hr : (1-s)/(1-t) ≤ s/t := (div_le_div_iff₀ h1 ht.1).2 (by nlinarith [ht.2.le])
    have hn : 0 ≤ (1-s)/(1-t) := div_nonneg (sub_nonneg.mpr hs.2.le) h1.le
    nlinarith [sq_nonneg (s/t-(1-s)/(1-t)), mul_nonneg hn (sub_nonneg.mpr hr)]

theorem dual_excess {s t : ℝ} (ht : t ∈ Ioo 0 1) :
    dual s t = 1 + (s-t)^2/(t*(1-t)) := by
  unfold dual
  field_simp [ht.1.ne', sub_ne_zero.mpr ht.2.ne']
  ring

/-- If tb solves the upper rate equation in E.2, the exact minimum
of the squared dual over the rate sublevel occurs at min tb s. -/
theorem least_on_sublevel {θ s tb b : ℝ} (hθ : 0 < θ) (hθs : θ < s)
    (hs : s < 1) (htb : tb ∈ Ico θ 1) (hroot : rate θ tb = b) :
    IsLeast (dual s '' {u | u ∈ Ioo 0 1 ∧ rate θ u ≤ b}) (dual s (min tb s)) := by
  have hm := rate_strict ⟨hθ, hθs.trans hs⟩
  have hmin : min tb s ∈ Ico θ 1 := ⟨le_min htb.1 hθs.le, (min_le_right _ _).trans_lt hs⟩
  refine ⟨⟨min tb s, ⟨⟨hθ.trans_le hmin.1, hmin.2⟩, hroot ▸ hm.monotoneOn hmin htb (min_le_left _ _)⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, ⟨hu, hub⟩, rfl⟩
  by_cases h : tb ≤ s
  · rw [min_eq_left h]
    apply dual_antitone ⟨hθ.trans hθs, hs⟩ _ ⟨hθ.trans_le htb.1, h⟩
    · by_contra! hgt
      have hlt := hm htb ⟨htb.1.trans hgt.le, hu.2⟩ hgt
      linarith
    · refine ⟨hu.1, ?_⟩
      by_contra! hgt
      have hlt := hm htb ⟨hθs.le.trans hgt.le, hu.2⟩ (h.trans_lt hgt)
      linarith
  · rw [min_eq_right (le_of_not_ge h), dual_excess ⟨hθ.trans hθs, hs⟩, dual_excess hu]
    have hz : (s-s)^2 / (s*(1-s)) = 0 := by simp
    rw [hz, add_zero]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)))

/-- Taking square roots preserves the minimum of the nonnegative squared objective. -/
theorem least_gain {θ s tb b : ℝ} (hθ : 0 < θ) (hθs : θ < s)
    (hs : s < 1) (htb : tb ∈ Ico θ 1) (hroot : rate θ tb = b) :
    IsLeast ((fun u => Real.sqrt (dual s u)) '' {u | u ∈ Ioo 0 1 ∧ rate θ u ≤ b})
      (Real.sqrt (dual s (min tb s))) := by
  obtain ⟨⟨t, ht, he⟩, hmin⟩ := least_on_sublevel hθ hθs hs htb hroot
  refine ⟨⟨t, ht, congrArg Real.sqrt he⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact Real.sqrt_le_sqrt (hmin ⟨u, hu, rfl⟩)

/-- Cancellation of the common optimal gain in the E.1 formula for two scales. -/
theorem scale_ratio {s t V : ℝ} (ht : t ∈ Ioo 0 1) (hs : s < 1) (hV : 0 < V) :
    (s / (t*V)) / ((1-s)/((1-t)*V)) = s*(1-t)/(t*(1-s)) := by
  field_simp [ht.1.ne', sub_ne_zero.mpr ht.2.ne', sub_ne_zero.mpr hs.ne', hV.ne']

end MuonOutlier.TwoBlock
