import MuonOutlier.DirectionalBlockValues

/-! Stability at weak perturbations and the two equal-block examples following A.2. -/
namespace MuonOutlier.DirectionalBlock
open Set Filter Real BlockDual GaussianOptimum
open scoped Topology BigOperators
noncomputable section
variable {J : Type*} [Fintype J]

theorem shifted_at_zero (s d : J → ℝ) (i : J) :
    Tendsto (fun r => shifted s (fun j => r*d j) 1 i) (𝓝 0) (𝓝 (s i)) := by
  have hn : ContinuousAt (fun r : ℝ => s i - r*d i) 0 := by fun_prop
  have hd : ContinuousAt (fun r : ℝ => 1 - ∑ j, r*d j) 0 := by fun_prop
  have h : Tendsto (fun r : ℝ => (s i-r*d i)/(1-∑ j, r*d j)) (𝓝 0)
      (𝓝 ((s i-0*d i)/(1-∑ j, 0*d j))) :=
    hn.tendsto.div hd.tendsto (by simp)
  simpa [shifted,massScale] using h

/-- The shell threshold varies continuously with curvature strength at zero. -/
theorem threshold_at_zero {s θ : J → ℝ} (hs : ∀ i, 0 < s i)
    (hθ : ∀ i, 0 < θ i) (d : J → ℝ) :
    Tendsto (fun r => angularRate θ (shifted s (fun j => r*d j) 1)) (𝓝 0) (𝓝 (angularRate θ s)) := by
  unfold angularRate
  apply Filter.Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.div (shifted_at_zero s d i) (hs i).ne').log
    (div_pos (hθ i) (hs i)).ne')

/-- Continuity holds at every strength in the strict positivity region. -/
theorem threshold_continuous [Nonempty J] {s θ : J → ℝ} (hs : ∑ i, s i = 1)
    (hθ : ∀ i, 0 < θ i) (d : J → ℝ) {r : ℝ} (hr : ∀ i, r*d i < s i) :
    ContinuousAt (fun e => angularRate θ (shifted s (fun j => e*d j) 1)) r := by
  obtain ⟨hc,hp,_⟩ := shift_normalized (k:=fun j => r*d j) (t:=1) hs (by simpa using hr)
  have hcoord (i : J) : Tendsto (fun e => shifted s (fun j => e*d j) 1 i)
      (𝓝 r) (𝓝 (shifted s (fun j => r*d j) 1 i)) := by
    unfold shifted massScale at *
    simp only [one_mul] at *
    exact (tendsto_const_nhds.sub (tendsto_id.mul_const _)).div
      (tendsto_const_nhds.sub (tendsto_finsetSum _ (fun _ _ => tendsto_id.mul_const _))) hc.ne'
  apply Filter.Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.div (hcoord i) (hp i).ne').log
    (div_pos (hθ i) (hp i)).ne')

/-- One perturbation neighborhood works simultaneously for every ray endpoint in [0,1]. -/
theorem nonflat_near_zero {s θ : J → ℝ} (hne : s ≠ θ) (d : J → ℝ) :
    ∃ δ > 0, ∀ r : ℝ, |r| < δ → ∀ t ∈ Icc (0:ℝ) 1,
      shifted s (fun i => r*d i) t ≠ θ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h := ((shifted_at_zero s d i).eventually_ne hi)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro r hr t ht he
  have hrt : r*t ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg r) ht.2).trans_lt hr
  have hv := hball hrt
  change shifted s (fun j => r*t*d j) 1 i ≠ θ i at hv
  apply hv
  have hval := congrFun he i
  unfold shifted massScale at *
  simp only [one_mul, ← Finset.mul_sum] at *
  convert hval using 2 <;> ring

def equalShares : Fin 2 → ℝ := ![2/3,1/3]
def equalFractions : Fin 2 → ℝ := ![1/2,1/2]
def equalCharge (a : ℝ) : Fin 2 → ℝ := ![a/2,0]

theorem equal_block_example :
    shifted equalShares (equalCharge (1/3)) 1 = ![3/5,2/5] ∧
    angularRate equalFractions equalShares = log (9/8)/4 ∧
    angularRate equalFractions (shifted equalShares (equalCharge (1/3)) 1) = log (25/24)/4 ∧
    (∀ t ∈ Icc (0:ℝ) 1, 1/2 < shifted equalShares (equalCharge (1/3)) t 0) ∧
    shifted equalShares (equalCharge (2/3)) 1 = equalFractions := by
  have hp : shifted equalShares (equalCharge (1/3)) 1 = ![3/5,2/5] := by
    funext i
    fin_cases i <;> norm_num [shifted,massScale,equalShares,equalCharge,Fin.sum_univ_two]
  refine ⟨hp,?_,?_,?_,?_⟩
  · norm_num [angularRate,equalFractions,equalShares,Fin.sum_univ_two]
    have h := Real.log_mul (by norm_num : (3/4:ℝ) ≠ 0) (by norm_num : (3/2:ℝ) ≠ 0)
    norm_num at h
    linarith
  · rw [hp]
    norm_num [angularRate,equalFractions,Fin.sum_univ_two]
    have h := Real.log_mul (by norm_num : (5/6:ℝ) ≠ 0) (by norm_num : (5/4:ℝ) ≠ 0)
    norm_num at h
    linarith
  · intro t ht
    norm_num [shifted,massScale,equalShares,equalCharge,Fin.sum_univ_two]
    rw [lt_div_iff₀ (by linarith [ht.2])]
    linarith [ht.2]
  · funext i
    fin_cases i <;> norm_num [shifted,massScale,equalShares,equalFractions,equalCharge,Fin.sum_univ_two]

end
end MuonOutlier.DirectionalBlock
