import MuonOutlier.GridLayout
import Mathlib.MeasureTheory.Function.L2Space

namespace MuonOutlier.GridSpectrum
open Set Filter MeasureTheory Real SpectralSequence SpectralStability
open scoped Topology BigOperators ENNReal
noncomputable section

/-- Step functions on the full grid, with convergent levels on each fixed
block, converge in mean square to the geometric block profile. -/
theorem variable_levels {M : ℕ} (hM : 0<M) (v : ℕ→Fin M→ℝ) (w : Fin M→ℝ)
    (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (w j))) :
    Tendsto (fun n => ∫ t, (step (fun i : Fin n => v n (group hM i)) t-step w t)^2
      ∂DyadicSpectrum.unitLaw) atTop (𝓝 0) := by
  let u := fun n t => step (fun i : Fin n => v n (group hM i)) t
  have H (j : Fin M) : ∃ A : ℝ, ∀ n, |v n j|≤A := by
    obtain ⟨K,hK⟩ := (hv j).abs.bddAbove_range
    exact ⟨K,fun n=>hK (Set.mem_range_self n)⟩
  choose A hA using H
  let C := ∑ j, (|A j|+|w j|)
  have hc (j : Fin M) : |A j|+|w j|≤C :=
    Finset.single_le_sum (f:=fun k=>|A k|+|w k|) (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ j)
  have hC : 0≤C := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hf : ∀ n, AEStronglyMeasurable (fun t => (u n t-step w t)^2) DyadicSpectrum.unitLaw :=
    fun _ => ((step_integrable _).1.sub (step_integrable _).1).pow _
  have hdom n : ∀ᵐ t ∂DyadicSpectrum.unitLaw, ‖(u n t-step w t)^2‖≤(2*C)^2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with t ht
    obtain ⟨j,hj⟩ := has_cell hM ht
    have hu : |u n t|≤C := by
      cases n with
      | zero => simp [u,step,hC]
      | succ m =>
        obtain ⟨i,hi⟩ := has_cell (Nat.succ_pos m) ht
        rw [show u (m+1) t = v (m+1) (group hM i) from step_on_cell _ hi]
        exact (hA _ _).trans ((le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hc _)))
    rw [step_on_cell _ hj,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hw := (le_add_of_nonneg_left (abs_nonneg _)).trans (hc j)
    have hh := (abs_sub _ _).trans (add_le_add hu hw)
    nlinarith [sq_abs (u n t-w j),mul_self_le_mul_self (abs_nonneg _) hh]
  have hlim : ∀ᵐ t ∂DyadicSpectrum.unitLaw, Tendsto (fun n => (u n t-step w t)^2) atTop (𝓝 0) := by
    filter_upwards [rounded_ae hM (fun j => (j:ℝ)),
      ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with t htag ht
    obtain ⟨j,hj⟩ := has_cell hM ht
    have he : ∀ᶠ n in atTop, u n t = v n j := by
      filter_upwards [htag,eventually_gt_atTop (0:ℕ)] with n hh hn
      obtain ⟨i,hi⟩ := has_cell hn ht
      simp only [step_on_cell _ hi,step_on_cell _ hj] at hh
      have hg : group hM i=j := Fin.ext (by exact_mod_cast hh)
      simp only [u,step_on_cell _ hi,hg]
    simpa only [step_on_cell _ hj,sub_self,zero_pow (by decide : 2≠0)] using
      (((hv j).congr' (he.mono fun _ hz=>hz.symm)).sub_const (w j)).pow 2
  have H' := tendsto_integral_of_dominated_convergence (fun _ => (2*C)^2) hf (integrable_const _) hdom hlim
  simpa only [integral_zero] using H'

def size (f : ℝ→ℝ) := sqrt (∫ t, f t^2 ∂DyadicSpectrum.unitLaw)

theorem size_eq_norm {f : ℝ→ℝ} (hf : MemLp f 2 DyadicSpectrum.unitLaw) :
    size f=‖hf.toLp f‖ := by
  have he : ‖hf.toLp f‖^2 = ∫ t, f t^2 ∂DyadicSpectrum.unitLaw := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht,Real.inner_apply,←sq]
  unfold size
  rw [← he,sqrt_sq (norm_nonneg _)]

theorem step_memLp {n : ℕ} (x : Fin n → ℝ) : MemLp (step x) 2 DyadicSpectrum.unitLaw := by
  apply (memLp_two_iff_integrable_sq (step_integrable x).1).mpr
  cases n with
  | zero => simp [step]
  | succ n => exact (step_integrable _).congr (step_map_ae (Nat.succ_pos n) x (fun z=>z^2)).symm

/-- Continuity of the L² distance under independent approximation of both
profiles, in the ordinary square-integral convention of I.1. -/
theorem size_sub_limit {a b : ℝ→ℝ} {A B : ℕ→ℝ→ℝ}
    (ha : MemLp a 2 DyadicSpectrum.unitLaw) (hb : MemLp b 2 DyadicSpectrum.unitLaw)
    (hA : ∀ n, MemLp (A n) 2 DyadicSpectrum.unitLaw) (hB : ∀ n, MemLp (B n) 2 DyadicSpectrum.unitLaw)
    (hc : Tendsto (fun n=>size (A n-a)) atTop (𝓝 0)) (hd : Tendsto (fun n=>size (B n-b)) atTop (𝓝 0)) :
    Tendsto (fun n=>size (A n-B n)) atTop (𝓝 (size (a-b))) := by
  have h1 := tendsto_iff_dist_tendsto_zero.mpr
    (show Tendsto (fun n => dist ((hA n).toLp _) (ha.toLp _)) atTop (𝓝 0) by
      simpa only [dist_eq_norm_sub, ← MemLp.toLp_sub, ← size_eq_norm] using hc)
  have h2 := tendsto_iff_dist_tendsto_zero.mpr
    (show Tendsto (fun n => dist ((hB n).toLp _) (hb.toLp _)) atTop (𝓝 0) by
      simpa only [dist_eq_norm_sub, ← MemLp.toLp_sub, ← size_eq_norm] using hd)
  simpa only [← MemLp.toLp_sub, ← size_eq_norm] using (h1.sub h2).norm

end
end MuonOutlier.GridSpectrum
