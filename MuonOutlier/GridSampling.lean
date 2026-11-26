import MuonOutlier.GridSpectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Approximation of a fixed block profile on varying finite-width grids. -/
namespace MuonOutlier.GridSpectrum
open MeasureTheory Filter Real Set
open scoped Topology BigOperators ENNReal
noncomputable section

def left {n : ℕ} (i : Fin n) : ℝ := (i:ℝ)/n

theorem left_mem {n : ℕ} (i : Fin n) : left i∈Ico (0:ℝ) 1 := by
  have hn : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,(div_lt_one hn).mpr (by exact_mod_cast i.isLt)⟩

def group {M n : ℕ} (hM : 0<M) (i : Fin n) : Fin M :=
  Classical.choose (has_cell hM (left_mem i))

theorem group_mem {M n : ℕ} (hM : 0<M) (i : Fin n) : left i∈cell M (group hM i) :=
  Classical.choose_spec (has_cell hM (left_mem i))

theorem eval_unique {M : ℕ} {i j : Fin M} {t : ℝ} (hi : t∈cell M i) (hj : t∈cell M j) : i=j := by
  by_contra h
  exact Set.disjoint_left.mp (cells_disjoint M h) hi hj

theorem rounded_ae {M : ℕ} (hM : 0<M) (v : Fin M → ℝ) :
    ∀ᵐ t ∂DyadicSpectrum.unitLaw, ∀ᶠ n : ℕ in atTop, step (fun i : Fin n => v (group hM i)) t=step v t := by
  have hnull (j : Fin M) : ∀ᵐ t ∂DyadicSpectrum.unitLaw, t ≠ left j :=
    (ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) _))
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico,
    (ae_all_iff.mpr hnull)] with t ht hends
  obtain ⟨j,hj⟩ := has_cell hM ht
  have hd : 0<t-left j := sub_pos.mpr (lt_of_le_of_ne hj.1 (hends j).symm)
  have htend : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),htend.eventually_lt_const hd] with n hn hsmall
  obtain ⟨i,hi⟩ := has_cell hn ht
  have hin : left i∈cell M j := by
    have hr := hi.2
    change t < ((i:ℝ)+1)/n at hr
    rw [add_div] at hr
    exact ⟨by change left j ≤ (i:ℝ)/n; linarith,hi.1.trans_lt hj.2⟩
  rw [step_on_cell _ hi,step_on_cell _ hj,eval_unique (group_mem hM i) hin]

theorem integral_sampled_sq {M : ℕ} (hM : 0<M) (v : Fin M → ℝ) :
    Tendsto (fun n => ∫ t, (step (fun i : Fin n => v (group hM i)) t-step v t)^2
      ∂DyadicSpectrum.unitLaw) atTop (𝓝 0) := by
  let C := ∑ j, |v j|
  have hC : 0≤C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle j : |v j|≤C := Finset.single_le_sum (f:=fun i=>|v i|) (fun i _=>abs_nonneg _) (Finset.mem_univ j)
  let u := fun n t => step (fun i : Fin n => v (group hM i)) t
  have hm (n : ℕ) : AEStronglyMeasurable (fun t => (u n t-step v t)^2) DyadicSpectrum.unitLaw :=
    ((step_integrable _).1.sub (step_integrable _).1).pow _
  have hbound (n : ℕ) : ∀ᵐ t ∂DyadicSpectrum.unitLaw, ‖(u n t-step v t)^2‖≤(2*C)^2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with t ht
    obtain ⟨j,hj⟩ := has_cell hM ht
    have hu : |u n t|≤C := by
      cases n with
      | zero => simp [u,step,hC]
      | succ m =>
        obtain ⟨i,hi⟩ := has_cell (Nat.succ_pos m) ht
        simpa only [u,step_on_cell _ hi] using hle (group hM i)
    rw [step_on_cell _ hj,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hh := (abs_sub _ _).trans (add_le_add hu (hle j))
    nlinarith [sq_abs (u n t-v j),mul_self_le_mul_self (abs_nonneg _) hh]
  have hlim : ∀ᵐ t ∂DyadicSpectrum.unitLaw, Tendsto (fun n => (u n t-step v t)^2) atTop (𝓝 0) := by
    filter_upwards [rounded_ae hM v] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with n hn
    simp [u,hn]
  have H := tendsto_integral_of_dominated_convergence (fun _ => (2*C)^2) hm (integrable_const _)
    hbound hlim
  simpa only [integral_zero] using H

end
end MuonOutlier.GridSpectrum
