import MuonOutlier.QuadraticIntervalSlices
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Exact finite-width concentration for weighted standard chi variables in E.3. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real Set QuadraticInterval
open scoped ENNReal BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- If the weights are bounded by ell and sum to one, the positive tail of
the weighted chi radius has Gaussian scale sqrt ell. -/
theorem weighted_chi_tail (w : ι → ℝ) {ell : ℝ} (hl : 0 < ell) (hw : ∀ i, 0 ≤ w i)
    (hcap : ∀ i, w i ≤ ell) (hs : ∑ i, w i = 1) (v : ℝ) (hv : 0 ≤ v) :
    (normals ι).real {g | 1+v ≤ sqrt (raw w g)} ≤ exp (-(v^2)/(2*ell)) := by
  let s := 1+v
  let d := (s^2)⁻¹
  let p := fun i => w i/ell
  let D := fun i => (1-p i)*1+p i*d
  let k := fun i => (sqrt (D i))⁻¹
  have hs0 : 0 < s := by unfold s; linarith
  have hd0 : 0 < d := inv_pos.mpr (sq_pos_of_pos hs0)
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ (by unfold s; nlinarith [sq_nonneg v])
  have hp i : 0 ≤ p i := div_nonneg (hw i) hl.le
  have hp1 i : p i ≤ 1 := (div_le_one hl).mpr (hcap i)
  have hD i : 0 < D i := by
    unfold D
    calc
      0 < d := hd0
      _ = (1-p i)*d+p i*d := by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hd1 (sub_nonneg.mpr (hp1 i))) _
  have hk i : 0 < k i := inv_pos.mpr (sqrt_pos.mpr (hD i))
  have hks i : 1/(k i)^2 = D i := by simp [k,inv_pow,Real.sq_sqrt (hD i).le]
  have hlog i : log (k i) ≤ p i*log s := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (x:=(1:ℝ)) (y:=d)
      (by norm_num) hd0 (sub_nonneg.mpr (hp1 i)) (hp i) (by ring)
    simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add] at h
    change p i*log d ≤ log (D i) at h
    rw [show log d = - (2*log s) by simp [d,Real.log_inv,Real.log_pow]] at h
    rw [show log (k i) = -(log (D i)/2) by simp [k,Real.log_inv,Real.log_sqrt (hD i).le]]
    linarith
  let E := {g : ι → ℝ | 1+v ≤ sqrt (raw w g)}
  have hE : MeasurableSet E := measurableSet_le measurable_const ((raw_measurable w).sqrt)
  have hlik (g) (hg : g ∈ E) : ∑ i, (log (k i)+(1/(k i)^2-1)*(g i)^2/2) ≤ -(v^2)/(2*ell) := by
    have hn : s^2 ≤ raw w g := by
      have h0 : 0 ≤ raw w g := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      have h := mul_self_le_mul_self hs0.le (show s ≤ sqrt (raw w g) from hg)
      nlinarith [Real.sq_sqrt h0]
    have hcoef i : (1/(k i)^2-1)*(g i)^2/2 = ((d-1)/(2*ell))*(w i*(g i)^2) := by
      rw [hks]
      dsimp [D,p]
      ring
    have hlin : ∑ i, p i*log s = log s/ell := by dsimp [p]; simp [div_mul_eq_mul_div,← Finset.sum_div,← Finset.sum_mul,hs]
    have hh : ∑ i, (log (k i)+(1/(k i)^2-1)*(g i)^2/2) ≤ log s/ell + ((d-1)/(2*ell))*raw w g := by
      simp_rw [hcoef]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hlin]
      exact add_le_add_left (Finset.sum_le_sum (fun i _ => hlog i)) _
    have hr := mul_le_mul_of_nonpos_left hn (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd1) (by positivity) : (d-1)/(2*ell) ≤ 0)
    have hlin2 : log s ≤ v := by have h := log_le_sub_one_of_pos hs0; dsimp [s] at h; linarith
    have hid : d*s^2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hs0).ne'
    apply hh.trans
    calc
      _ ≤ log s/ell + ((d-1)/(2*ell))*s^2 := add_le_add_right hr _
      _ ≤ _ := by
        field_simp
        dsimp [s] at hid ⊢
        nlinarith
  have H := compare_variances k hk hE hlik
  have hub : (normals ι).real {x | (fun i => k i*x i) ∈ E} ≤ 1 := by
    simp
  exact H.trans ((mul_le_mul_of_nonneg_left hub (exp_pos _).le).trans_eq (mul_one _))

/-- Integrating the positive tail from d yields the precise finite-width
hinge error, including its half-Gaussian factor. -/
theorem weighted_chi_hinge (w : ι → ℝ) {ell B d : ℝ} (hl : 0 < ell)
    (hw : ∀ i, 0 ≤ w i) (hcap : ∀ i, w i ≤ ell) (hs : ∑ i, w i = 1)
    (hB : 0 < B) (hd : 0 ≤ d) (hlog : d^2/(2*ell) = log B) :
    B*(∫ g, max (sqrt (raw w g)-1-d) 0 ∂normals ι) ≤ sqrt (π*ell/2) := by
  let A := fun g => max (sqrt (raw w g)-1-d) 0
  let b := (2*ell)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  have hA : Integrable A (normals ι) := by
    have him (i : ι) : Integrable (fun g : ι → ℝ => (g i)^2) (normals ι) :=
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
        ((memLp_id_gaussianReal' (μ := 0) (v:=1) 2 (by simp)).integrable_sq)
    have hraw : Integrable (raw w) (normals ι) := integrable_finsetSum _ (fun i _ => (him i).const_mul _)
    apply ((integrable_const (μ:=normals ι) (1:ℝ)).add hraw).mono'
    · apply Measurable.aestronglyMeasurable
      unfold A raw
      fun_prop
    · apply ae_of_all; intro g
      have hz : 0 ≤ raw w g := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      change ‖max _ 0‖ ≤ 1+raw w g
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      apply max_le _ (by linarith)
      nlinarith [Real.sq_sqrt hz,sq_nonneg (sqrt (raw w g)-1)]
  have htail (u : ℝ) (hu : u ∈ Ioi 0) : (normals ι).real {g | u < A g} ≤ B⁻¹ * exp (-b*u^2) := by
    have hu0 : 0 < u := hu
    have hsub : {g | u < A g} ⊆ {g | 1+(d+u) ≤ sqrt (raw w g)} := by
      intro g hg
      change u < max (sqrt (raw w g)-1-d) 0 at hg
      change 1+(d+u) ≤ sqrt (raw w g)
      rcases lt_max_iff.mp hg with h|h <;> linarith
    apply (measureReal_mono hsub).trans (le_trans (weighted_chi_tail w hl hw hcap hs _ (by linarith)) _)
    rw [← exp_log hB,← exp_neg,← exp_add,← hlog]
    apply exp_le_exp.mpr
    unfold b
    field_simp
    nlinarith [mul_nonneg hd hu0.le]
  have h := integral_mono_of_nonneg (μ := volume.restrict (Ioi (0:ℝ)))
    (ae_of_all _ (fun u => show 0 ≤ (normals ι).real {g | u < A g} from ENNReal.toReal_nonneg))
    ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hb).const_mul B⁻¹)
    ((ae_restrict_mem measurableSet_Ioi).mono htail)
  rw [← hA.integral_eq_integral_meas_lt (ae_of_all _ (fun _ => le_max_right _ _)),
    integral_const_mul, integral_gaussian_Ioi] at h
  have hhalf : sqrt (π/b) / 2 = sqrt (π*ell/2) := by
    rw [show π/b = 4*(π*ell/2) by dsimp [b]; rw [div_inv_eq_mul]; ring,sqrt_mul (by norm_num)]
    norm_num
  rw [hhalf] at h
  apply (mul_le_mul_of_nonneg_left h hB.le).trans_eq
  field_simp

end
end MuonOutlier.Moderate
