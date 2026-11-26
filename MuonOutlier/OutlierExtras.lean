import MuonOutlier.OutlierOptimality
import Mathlib.Analysis.Real.Pi.Bounds
/-! The arbitrary diverging slope and bounded log remainder in Section 3.1. -/
namespace MuonOutlier.OutlierOptimality
open MeasureTheory Filter Real SphereGain Asymptotics
open scoped Topology
noncomputable section
variable {F : ℕ → Type*} [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)]

theorem diverging_slope_gap {γ : ℝ} (hγ : 0<γ) (B : ℕ→ℝ) (hB : Tendsto B atTop atTop)
    (P : ∀ m,Fin (m+1)→F m) (hP : ∀ m, Orthonormal ℝ (P m)) :
    ∀ᶠ m : ℕ in atTop, let n := m+1; let x:=exp (-γ*(n:ℝ))
      let L := gain (uniformSphere n) (B n) (fun i => Spectrum.values m x i • P m i)
      let V := sSup (Set.range L)
      let W := sSup (Set.range (fun t : Set.Ici (0:ℝ) => L (fun i => (t:ℝ) • P m i)))
      BddAbove (Set.range L) ∧ W=1 ∧ 0≤V-1 ∧ V-1≤(1-x)/m ∧ V-1≤sqrt (2*π)*(1-x)/sqrt m := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hB.eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop (max N 1)] with m hm
  have hm1 : 1≤m := (le_max_right _ _).trans hm
  have hmR : 1≤(m:ℝ) := by exact_mod_cast hm1
  have hm0 : (0:ℝ)<m := lt_of_lt_of_le zero_lt_one hmR
  have hb : 2≤B (m+1) := hN _ (by omega)
  let x:=exp (-γ*((m+1:ℕ):ℝ))
  have hx : 0<x := exp_pos _
  have hx1 : x≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (Nat.cast_nonneg _))
  have hbulk : Spectrum.bulk m x ≤ B (m+1) := by
    apply le_trans _ hb
    rw [Spectrum.bulk,div_le_iff₀ hm0];linarith
  have hh := outlier_finite_gain m hm1 x hx hx1 _ (isotropic_of_rotationInvariant _ uniformSphere_rotationInvariant)
    (P m) (hP m) _ hbulk
  have hp := polar_gain_eq_one (uniformSphere (m+1)) (Nat.succ_pos m) (P m) (hP m)
    (Spectrum.values m x) (by simpa using Spectrum.sum_values m hm1 x) (B (m+1)) (by linarith)
  refine ⟨hh.1,hp,hh.2.1,hh.2.2,hh.2.2.trans ?_⟩
  have hsm := sqrt_pos.mpr hm0
  have hs1 : 1≤sqrt m := by simpa using sqrt_le_sqrt hmR
  have hπ : 1≤sqrt (2*π) := by
    have hpi : (1:ℝ) ≤ 2*π := by linarith [Real.pi_gt_three]
    simpa using sqrt_le_sqrt hpi
  change (1-x)/m ≤ sqrt (2*π)*(1-x)/sqrt m
  rw [div_le_div_iff₀ hm0 hsm]
  have hle : sqrt m≤(m:ℝ) := by nlinarith [sq_sqrt hm0.le,mul_nonneg (sub_nonneg.mpr hs1) hsm.le]
  nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hx1),
    mul_le_mul_of_nonneg_right hπ (mul_nonneg (sub_nonneg.mpr hx1) hm0.le)]

theorem bounded_log_remainder {γ : ℝ} (hγ : 0<γ) (P : ∀ m,Fin (m+1)→F m) (hP : ∀ m, Orthonormal ℝ (P m)) :
    (fun m : ℕ => log (critical (Spectrum.values m (exp (-γ*((m+1:ℕ):ℝ)))) (P m))-γ*((m+1:ℕ):ℝ)/2)
      =O[atTop] (fun _ : ℕ => (1:ℝ)) := by
  apply IsBigO.of_bound (log 4+3)
  filter_upwards [eventually_ge_atTop (3:ℕ)] with m hm
  let n:=((m+1:ℕ):ℝ)
  let x:=exp (-γ*n)
  have hn : 0<n := by dsimp [n];positivity
  have hx : 0<x := exp_pos _
  have hx1 : x<1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hn)
  obtain ⟨hl,hu⟩ := critical_bounds m hm hx hx1 (P m) (hP m)
  have h0 : 0<(4*exp 3)⁻¹/sqrt x := by positivity
  have hL := log_le_log h0 hl
  have hU := log_le_log (h0.trans_le hl) hu
  rw [log_div (by positivity) (sqrt_pos.mpr hx).ne', log_inv,log_mul (by norm_num) (exp_pos _).ne', log_exp,log_sqrt hx.le] at hL
  rw [log_div (by norm_num) (sqrt_pos.mpr hx).ne',log_sqrt hx.le] at hU
  have he : log x = -γ*n := Real.log_exp _
  rw [he] at hL hU
  rw [Real.norm_eq_abs,norm_one,mul_one,abs_le]
  change -(log 4+3)≤log (critical (Spectrum.values m x) (P m))-γ*n/2 ∧
    log (critical (Spectrum.values m x) (P m))-γ*n/2 ≤ log 4+3
  exact ⟨by linarith,by linarith⟩
end
end MuonOutlier.OutlierOptimality
