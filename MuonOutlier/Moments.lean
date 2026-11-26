import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Model-level building blocks of the exact-threshold problem. A real density
is feasible only when nonnegative, normalized and bounded a.e., with the
prescribed coordinate moments. An empty feasible set has infinite cost. -/
namespace MuonOutlier.Moments

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω]

def Feasible (μ : Measure Ω) (v : Ω → ι → ℝ) (C : Matrix ι ι ℝ)
    (K : ℝ≥0) (f : Ω → ℝ) : Prop :=
  Integrable f μ ∧ (∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ K) ∧ (∫ ω, f ω ∂μ) = 1 ∧
  ∀ i j, Integrable (fun ω => f ω * v ω i * v ω j) μ ∧
    (∫ ω, f ω * v ω i * v ω j ∂μ) = C i j

noncomputable def cap (μ : Measure Ω) (v : Ω → ι → ℝ) (C : Matrix ι ι ℝ) : ℝ≥0∞ :=
  sInf {k | ∃ (K : ℝ≥0) (f : Ω → ℝ), k = K ∧ Feasible μ v C K f}

/-- The law is expressed in coordinates with a null eigenvector as direction i.
An input with nonzero i-th coordinate a.e. cannot support a normalized
nonnegative density with zero i-th diagonal second moment. -/
theorem cap_top_of_zero_diagonal {μ : Measure Ω} {v : Ω → ι → ℝ}
    {C : Matrix ι ι ℝ} (i : ι) (hC : C i i = 0) (hv : ∀ᵐ ω ∂μ, v ω i ≠ 0) :
    cap μ v C = ⊤ := by
  unfold cap
  have hempty : {k : ℝ≥0∞ | ∃ (K : ℝ≥0) (f : Ω → ℝ),
      k = K ∧ Feasible μ v C K f} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro k ⟨K, f, _, _, hbound, hnorm, hm⟩
    have hnon : 0 ≤ᵐ[μ] (fun ω => f ω * v ω i * v ω i) := by
      filter_upwards [hbound] with ω hω
      change 0 ≤ f ω * v ω i * v ω i
      nlinarith [mul_nonneg hω.1 (sq_nonneg (v ω i))]
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnon (hm i i).1).1 ((hm i i).2.trans hC)
    have hf : f =ᵐ[μ] 0 := by
      filter_upwards [hz, hv] with ω hω hn
      change f ω * v ω i * v ω i = 0 at hω
      simpa [mul_eq_zero, hn] using hω
    have hi := integral_congr_ae hf
    simp [hnorm] at hi
  rw [hempty, sInf_empty]

/-- If the reference covariance equals C, the normalized density one is optimal. -/
theorem cap_reference [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → ι → ℝ} {C : Matrix ι ι ℝ}
    (hprod : ∀ i j, Integrable (fun ω => v ω i * v ω j) μ)
    (hm : ∀ i j, (∫ ω, v ω i * v ω j ∂μ) = C i j) : cap μ v C = 1 := by
  apply le_antisymm
  · apply sInf_le
    refine ⟨1, fun _ => 1, by simp, integrable_const _, ?_, by simp, ?_⟩
    · exact Eventually.of_forall (fun _ => by simp)
    · intro i j
      simpa using And.intro (hprod i j) (hm i j)
  · apply le_sInf
    rintro k ⟨K, f, rfl, hi, hbound, hnorm, _⟩
    have hh := integral_mono_ae hi (integrable_const (K : ℝ)) (hbound.mono fun _ h => h.2)
    simp [hnorm] at hh
    exact_mod_cast hh

/-- D.1, the threshold-density rearrangement. The integrability premises
state exactly which expectations occur in the comparison. -/
theorem tail_moment_max {μ : Measure Ω} (U f : Ω → ℝ) (q K : ℝ)
    (hf : Integrable f μ) (hfU : Integrable (fun ω => f ω * U ω) μ)
    (hk : Integrable (fun ω => if q ≤ U ω then K else 0) μ)
    (hkU : Integrable (fun ω => (if q ≤ U ω then K else 0) * U ω) μ)
    (hmass : (∫ ω, f ω ∂μ) = ∫ ω, (if q ≤ U ω then K else 0) ∂μ)
    (hbound : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ K) :
    (∫ ω, f ω * U ω ∂μ) ≤ ∫ ω, (if q ≤ U ω then K else 0) * U ω ∂μ := by
  let g : Ω → ℝ := fun ω => if q ≤ U ω then K else 0
  have hp : ∀ᵐ ω ∂μ, f ω * U ω - f ω * q ≤ g ω * U ω - g ω * q := by
    filter_upwards [hbound] with ω hω
    by_cases h : q ≤ U ω
    · simp only [g, ite_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hω.2)]
    · simp only [g, ite_eq_right h, zero_mul, sub_zero]
      nlinarith [mul_nonneg hω.1 (sub_nonneg.2 (le_of_not_ge h))]
  have h := integral_mono_ae (hfU.sub (hf.mul_const q)) (hkU.sub (hk.mul_const q)) hp
  change (∫ ω, f ω * U ω - f ω * q ∂μ) ≤ ∫ ω, g ω * U ω - g ω * q ∂μ at h
  rw [integral_sub hfU (hf.mul_const q), integral_sub hkU (hk.mul_const q),
      integral_mul_const, integral_mul_const, hmass] at h
  linarith

/-- Tangent bound at one for inverse powers. The proof uses the tangent
inequalities for exp and log, so no endpoint extension at zero is needed. -/
theorem inverse_power_tangent {w p : ℝ} (hw : 0 < w) (hp : 0 ≤ p) :
    1 - p * (w-1) ≤ w ^ (-p) := by
  rw [Real.rpow_def_of_pos hw]
  have hlog := Real.log_le_sub_one_of_pos hw
  have hexp := Real.add_one_le_exp (Real.log w * (-p))
  nlinarith [mul_le_mul_of_nonneg_left hlog hp]

/-- Jensen and the cap in the determinant lower bound of B.2. The two
model-specific integral identities (weighted mean of w, unweighted
inverse-power integral equal to sqrt(det T)) are explicit inputs. -/
theorem determinant_lower_from_integrals {μ : Measure Ω} {w f : Ω → ℝ}
    {K p d : ℝ} (hp : 0 ≤ p) (hpos : ∀ᵐ ω ∂μ, 0 < w ω)
    (hcap : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ K)
    (hf : Integrable f μ) (hfw : Integrable (fun ω => f ω*w ω) μ)
    (hr : Integrable (fun ω => w ω ^ (-p)) μ)
    (hfr : Integrable (fun ω => f ω * w ω ^ (-p)) μ)
    (hf1 : (∫ ω, f ω ∂μ) = 1) (hfw1 : (∫ ω, f ω*w ω ∂μ) = 1)
    (hid : (∫ ω, w ω ^ (-p) ∂μ) = d) :
    1 ≤ K * d := by
  have ht : ∀ᵐ ω ∂μ, (1+p)*f ω - p*(f ω*w ω) ≤ f ω*w ω^(-p) := by
    filter_upwards [hpos, hcap] with ω hw hω
    nlinarith [mul_le_mul_of_nonneg_left (inverse_power_tangent hw hp) hω.1]
  have h₁ := integral_mono_ae ((hf.const_mul (1+p)).sub (hfw.const_mul p)) hfr ht
  change (∫ ω, (1+p)*f ω - p*(f ω*w ω) ∂μ) ≤ ∫ ω, f ω*w ω^(-p) ∂μ at h₁
  rw [integral_sub (hf.const_mul (1+p)) (hfw.const_mul p), integral_const_mul,
      integral_const_mul, hf1, hfw1] at h₁
  have hu : ∀ᵐ ω ∂μ, f ω * w ω ^ (-p) ≤ K * w ω ^ (-p) := by
    filter_upwards [hcap, hpos] with ω hc hw
    exact mul_le_mul_of_nonneg_right hc.2 (Real.rpow_nonneg hw.le _)
  have h₂ := integral_mono_ae hfr (hr.const_mul K) hu
  rw [integral_const_mul, hid] at h₂
  linarith

end MuonOutlier.Moments
