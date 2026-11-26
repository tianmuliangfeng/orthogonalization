import MuonOutlier.ContinuumZeroGaussian
import MuonOutlier.ContinuumZeroThreshold

namespace MuonOutlier.ContinuumZero
open MeasureTheory ProbabilityTheory Filter Set Real
open GridSpectrum DyadicSpectrum SpectralSequence SpectralMatrixLimit MatrixBlockObjective
open ContinuumGaussian BlockDual
open scoped Topology BigOperators ENNReal
noncomputable section
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

/-- Both unrestricted width limits from the original matrix objectives,
and both actual polar-ray limits. Finite-width profiles may converge to
a profile that vanishes on a set of positive measure. -/
theorem matrix_limits (A : ∀ n, Fin n → ℝ) (hA : ∀ n i,0 ≤ A n i)
    (h1 : ∀ᶠ n in atTop, (∑ i, A n i)/(n:ℝ)=1) {a : ℝ→ℝ} (h2 : MemLp a 2 unitLaw)
    (hn : ∀ᵐ x ∂unitLaw,0 ≤ a x) (hlim : Tendsto (fun n => size (step (A n)-a)) atTop (𝓝 0))
    (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∃ hm : ∫ x, a x ∂unitLaw = 1,
      FiniteLimit (widthSphere A B P) (sphereValue a B.b) ∧
      FiniteLimit (widthGaussian A B P) (gaussian (h2.integrable (by norm_num)) hn hm B.b) ∧
      FiniteLimit (fun n => ContinuumPolar.ray (ambientSphere n) 1 (B.slope n) (A n) (P n)) 1 ∧
      FiniteLimit (fun n => ContinuumPolar.ray (stdGaussian (Input (Fin n))) (1/sqrt n)
        (B.slope n) (A n) (P n)) (LargeBudget.polar B.b) := by
  have hm := normalized_limit A h2 h1 hlim
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  let Y := fun k n => mix (fraction k) ∘ A n
  have hY (k n i) : 0 ≤ Y k n i :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (fraction_bounds k).2) (hA n i)) (fraction_bounds k).1.le
  have hnorm k : ∀ᶠ n in atTop, (∑ i,Y k n i)/(n:ℝ)=1 := by
    filter_upwards [h1,eventually_gt_atTop (0:ℕ)] with n hh hn'
    have hnp : (n:ℝ)≠0 := (Nat.cast_pos.mpr hn').ne'
    have hs := (div_eq_one_iff_eq hnp).mp hh
    simp only [Y,Function.comp_apply,mix,Finset.sum_add_distrib,← Finset.mul_sum,hs,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (div_eq_one_iff_eq hnp).mpr;ring
  have hprev k := (ContinuumMatrix.limiting_spectrum (Y k) (hY k) (hnorm k) (mix_mem h2 _)
    (mix_pos hn k) (mix_step_limit A (fraction k) hlim) B P hP).choose_spec
  have hcmp k := matrix_comparison A (Y k) hA (hY k) h2 (mix_mem h2 _) hlim
    (mix_step_limit A (fraction k) hlim) B P hP (hprev k).sphere_width (hprev k).gaussian_width
  have hs := mix_sphere_limit h2 hn hm B.nonneg
  have hg := mix_gaussian_limit h2 hn hm B.b
  have hdist : Tendsto (fun k => sqrt (2*π)*size (a-(mix (fraction k) ∘ a))) atTop (𝓝 0) := by
    have h := (fraction_limit.abs.mul_const (size (fun x => a x-1))).const_mul (sqrt (2*π))
    simp only [abs_zero,zero_mul,mul_zero] at h
    exact h.congr (fun k => congrArg (fun x=>sqrt (2*π)*x) (mix_distance (fraction k) a).symm)
  have hswidth := width_limit (hcmp 0).1.1 hs hdist (fun k => (hcmp k).1.2)
  have hgwidth := width_limit (hcmp 0).2.1 hg hdist (fun k => (hcmp k).2.2)
  let D := approximant (mix (fraction 0) ∘ a) 0 (mix_mem h2 _) (mix_pos hn 0)
    (mix_normalized ha hm _)
  have hr := ContinuumPolar.width_ray_limits D B A (by simpa only [←Finset.sum_div] using h1) P hP
  exact ⟨hm,hswidth,hgwidth,hr⟩

end
end MuonOutlier.ContinuumZero
