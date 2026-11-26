import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Implications of the finite-width estimates used in the manuscript.
The probability and optimization estimates enter as explicit hypotheses. -/

namespace MuonOutlier.Consequences

open Filter
open scoped Topology

/-- Convert the determinant comparison of Theorem 2.2 to additive bounds. -/
theorem threshold_log_bounds {K d n : ℝ} (hK : 0 < K) (hd : 0 < d)
    (hlo : 1 ≤ K * Real.sqrt d) (hhi : K * Real.sqrt d ≤ 500 * n) :
    -(Real.log d / 2) ≤ Real.log K ∧
    Real.log K ≤ -(Real.log d / 2) + Real.log (500 * n) := by
  have hs := Real.sqrt_pos.2 hd
  have h₁ := Real.log_nonneg hlo
  have h₂ := Real.log_le_log (mul_pos hK hs) hhi
  rw [Real.log_mul hK.ne' hs.ne', Real.log_sqrt hd.le] at h₁ h₂
  constructor <;> linarith

/-- A polynomial prefactor of at most 500 times the width preserves the exponent. -/
theorem threshold_rate {K d : ℕ → ℝ} {r : ℝ}
    (hdRate : Tendsto (fun m : ℕ => -Real.log (d m) / (2 * ((m : ℝ) + 1)))
      atTop (𝓝 r))
    (hcompare : ∀ᶠ m : ℕ in atTop, 0 < K m ∧ 0 < d m ∧
      1 ≤ K m * Real.sqrt (d m) ∧ K m * Real.sqrt (d m) ≤ 500 * ((m : ℝ) + 1)) :
    Tendsto (fun m : ℕ => Real.log (K m) / ((m : ℝ) + 1)) atTop (𝓝 r) := by
  let width := fun m : ℕ => (m : ℝ) + 1
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m => Real.log (width m) / width m) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hw
  have herror : Tendsto (fun m => Real.log (500 * width m) / width m) atTop (𝓝 0) := by
    have h := (hw.const_div_atTop (Real.log 500)).add hlog
    rw [add_zero] at h
    apply h.congr
    intro m
    have hwpos : 0 < width m := by dsimp [width]; positivity
    rw [Real.log_mul (by norm_num : (500 : ℝ) ≠ 0) hwpos.ne', add_div]
  let main := fun m => -Real.log (d m) / (2 * width m)
  have hmain : Tendsto main atTop (𝓝 r) := hdRate
  have hupper : Tendsto (fun m => main m + Real.log (500 * width m) / width m)
      atTop (𝓝 r) := by simpa using hmain.add herror
  have hboth : ∀ᶠ m in atTop, main m ≤ Real.log (K m) / width m ∧
      Real.log (K m) / width m ≤ main m + Real.log (500 * width m) / width m := by
    filter_upwards [hcompare] with m hm
    obtain ⟨hK, hd, hlow, hhigh⟩ := hm
    obtain ⟨ha, hb⟩ := threshold_log_bounds hK hd hlow hhigh
    have hw0 : 0 ≤ width m := by dsimp [width]; positivity
    have ha' := div_le_div_of_nonneg_right ha hw0
    have hb' := div_le_div_of_nonneg_right hb hw0
    change -(Real.log (d m) / 2) / width m ≤ _ at ha'
    change _ ≤ (-(Real.log (d m) / 2) + Real.log (500 * width m)) / width m at hb'
    rw [add_div] at hb'
    have hrewrite : -(Real.log (d m) / 2) / width m = main m := by
      change -(Real.log (d m) / 2) / width m = -Real.log (d m) / (2 * width m)
      rw [← neg_div, div_div]
    rw [hrewrite] at ha' hb'
    exact ⟨ha', hb'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hupper
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)

/-- Lift a pointwise comparison with the flat objective to a bound on the supremum. -/
theorem gain_gap_of_comparison {ι : Type*} {gain flat : ι → ℝ} {V δ : ℝ}
    (hsup : IsLUB (Set.range gain) V) (hpolar : ∃ q, gain q = 1)
    (hflat : ∀ q, flat q ≤ 1) (hδ : 0 ≤ δ)
    (hclose : ∀ q, 0 ≤ gain q → gain q - flat q ≤ δ) :
    0 ≤ V - 1 ∧ V - 1 ≤ δ := by
  obtain ⟨q, hq⟩ := hpolar
  have hlow : 1 ≤ V := hsup.1 ⟨q, hq⟩
  have hhigh : V ≤ 1 + δ := hsup.2 (by
    rintro y ⟨p, rfl⟩
    by_cases hp : 0 ≤ gain p
    · linarith [hclose p hp, hflat p]
    · linarith)
  constructor <;> linarith

/-- The normalized gain gap vanishes under an eventual inverse-square-root bound. -/
theorem gain_gap_tendsto_zero {V : ℕ → ℝ} {C : ℝ}
    (hgap : ∀ᶠ m : ℕ in atTop, 0 ≤ V m - 1 ∧ V m - 1 ≤ C / Real.sqrt m) :
    Tendsto (fun m => V m - 1) atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' (hgap.mono fun _ h => h.1) (hgap.mono fun _ h => h.2)
    (hs.const_div_atTop C)

end MuonOutlier.Consequences
