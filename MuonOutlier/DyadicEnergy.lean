import MuonOutlier.DyadicSpectrum
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Squared-error and norm convergence for the dyadic spectral profiles. -/
namespace MuonOutlier.DyadicSpectrum
open Set MeasureTheory Filter Real
open scoped Topology ENNReal

theorem square_decomposition {a : ℝ → ℝ} (ha : MemLp a 2 unitLaw) (n : ℕ) :
    (∫ x, (average a n x-a x)^2 ∂unitLaw) =
       (∫ x, a x^2 ∂unitLaw) - ∫ x, average a n x^2 ∂unitLaw := by
  let f := average a n
  have hf : MemLp f 2 unitLaw := ha.condExp (by norm_num)
  have hfa : Integrable (f*a) unitLaw := hf.integrable_mul ha
  have hpair : (∫ x, f x * a x ∂unitLaw) = ∫ x, f x^2 ∂unitLaw := by
    calc
      _ = ∫ x, (unitLaw[f*a | filtration n]) x ∂unitLaw := (integral_condExp (filtration.le n)).symm
      _ = _ := integral_congr_ae <| (condExp_mul_of_stronglyMeasurable_left
        (show StronglyMeasurable[filtration n] f from stronglyMeasurable_condExp) hfa
        (ha.integrable (by norm_num))).mono (fun x hx => by simpa [sq,f,average] using hx)
  have h1 : Integrable (fun x => f x^2-2*(f x*a x)) unitLaw := hf.integrable_sq.sub (hfa.const_mul 2)
  have h2 x : (f x-a x)^2 = f x^2-2*(f x*a x)+a x^2 := by ring
  change (∫ x, (f x-a x)^2 ∂unitLaw) = _
  have h2i : Integrable (fun x => 2*(f x*a x)) unitLaw := hfa.const_mul 2
  simp only [h2,integral_add h1 ha.integrable_sq]
  rw [integral_sub hf.integrable_sq h2i,integral_const_mul,hpair]
  change (∫ x, f x^2 ∂unitLaw)-2*(∫ x, f x^2 ∂unitLaw)+(∫ x, a x^2 ∂unitLaw) = _
  dsimp only [f];ring

theorem averages_l2 {a : ℝ → ℝ} (ha : MemLp a 2 unitLaw) :
    Tendsto (fun n => ∫ x, (average a n x-a x)^2 ∂unitLaw) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, average a n x^2 ∂unitLaw) atTop (𝓝 (∫ x, a x^2 ∂unitLaw)) := by
  have hf (n : ℕ) : MemLp (average a n) 2 unitLaw := ha.condExp (by norm_num)
  let F n x := min (average a n x ^ 2) (a x ^ 2)
  have hm n : AEStronglyMeasurable (F n) unitLaw :=
    ((hf n).integrable_sq.1.aemeasurable.min ha.integrable_sq.1.aemeasurable).aestronglyMeasurable
  have hpos n x : 0 ≤ F n x := le_min (sq_nonneg _) (sq_nonneg _)
  have hdom n x : ‖F n x‖ ≤ a x^2 := by rw [Real.norm_eq_abs,abs_of_nonneg (hpos n x)];exact min_le_right _ _
  have hconv : ∀ᵐ x ∂unitLaw, Tendsto (fun n => F n x) atTop (𝓝 (a x^2)) := by
    filter_upwards [averages_ae (ha.integrable (by norm_num))] with x hx
    have hh := (hx.pow 2).min (tendsto_const_nhds (x := a x^2))
    rw [min_self] at hh
    exact hh
  have hmin := tendsto_integral_of_dominated_convergence (fun x => a x^2) hm ha.integrable_sq
    (fun n => Eventually.of_forall (hdom n)) hconv
  have hle n : (∫ x, F n x ∂unitLaw) ≤ ∫ x, average a n x^2 ∂unitLaw := by
    apply integral_mono _ (hf n).integrable_sq (fun x => min_le_left _ _)
    exact ha.integrable_sq.mono' (hm n) (Eventually.of_forall (hdom n))
  have hup n : (∫ x, average a n x^2 ∂unitLaw) ≤ ∫ x, a x^2 ∂unitLaw := by
    apply sub_nonneg.mp
    rw [← square_decomposition ha n]
    exact MeasureTheory.integral_nonneg fun x => sq_nonneg _
  have hout := tendsto_of_tendsto_of_tendsto_of_le_of_le hmin tendsto_const_nhds hle hup
  refine ⟨?_,hout⟩
  have hh := (tendsto_const_nhds (x := ∫ x, a x^2 ∂unitLaw)).sub hout
  rw [sub_self] at hh
  exact hh.congr (fun n => (square_decomposition ha n).symm)

end MuonOutlier.DyadicSpectrum
