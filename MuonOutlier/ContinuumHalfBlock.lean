import MuonOutlier.ContinuumZeroBlocks
import MuonOutlier.TwoBlock

namespace MuonOutlier.ContinuumZero
open Set Real TwoBlock
noncomputable section

/-- The active upper angular cutoff for two equally populated blocks. -/
def halfCut (b : ℝ) := (1 + sqrt (1-exp (-4*b)))/2

theorem halfCut_spec {b : ℝ} (hb : 0 ≤ b) :
    halfCut b ∈ Ico (1/2:ℝ) 1 ∧ rate (1/2) (halfCut b) = b := by
  let e := exp (-4*b)
  have he : 0 < e := exp_pos _
  have he1 : e ≤ 1 := by
    apply exp_le_one_iff.mpr
    linarith
  have hs := sq_sqrt (sub_nonneg.mpr he1)
  have hp := sqrt_nonneg (1-e)
  let t := halfCut b
  have ht : (1/2:ℝ) ≤ t := by dsimp [t,halfCut,e] at *;linarith
  have hl : t < 1 := by
    change (1+sqrt (1-e))/2 < 1
    nlinarith
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hprod : t*(1-t) = e/4 := by
    change ((1+sqrt (1-e))/2)*(1-(1+sqrt (1-e))/2)=e/4
    nlinarith
  have hlog := congrArg log hprod
  rw [log_mul ht0.ne' (sub_pos.mpr hl).ne',log_div he.ne' (by norm_num : (4:ℝ) ≠ 0)] at hlog
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  rw [h4,show log e = -4*b from log_exp _] at hlog
  refine ⟨⟨ht,hl⟩,?_⟩
  change rate (1/2) t = b
  unfold rate
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num,log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),log_one,zero_sub]
  linarith

/-- Exact minimized squared dual and gain gap for limiting nuclear
shares (1,0). The sublevel is the one in Corollary E.2. -/
theorem half_weak_block {b : ℝ} (hb : 0≤b) :
    IsLeast ((fun t => sqrt (dual 1 t)) '' {t | t ∈ Ioo 0 1 ∧ rate (1/2) t ≤ b})
      (1 / sqrt (halfCut b)) ∧ 0 < 1 / sqrt (halfCut b)-1 := by
  let t := halfCut b
  obtain ⟨ht,hr⟩ := halfCut_spec hb
  have ht0 : 0<t := lt_of_lt_of_le (by norm_num) ht.1
  have hval (u : ℝ) : sqrt (dual 1 u) = 1/sqrt u := by simp [dual]
  constructor
  · refine ⟨⟨t,⟨⟨ht0,ht.2⟩,hr.le⟩,hval t⟩,?_⟩
    rintro _ ⟨u,⟨hu,hrate⟩,rfl⟩
    have hu' : u ≤ t := by
      by_contra! h
      have hh := rate_strict (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) ht ⟨ht.1.trans h.le,hu.2⟩ h
      linarith
    change 1 / sqrt t ≤ sqrt (dual 1 u)
    rw [hval]
    exact one_div_le_one_div_of_le (sqrt_pos.mpr hu.1) (sqrt_le_sqrt hu')
  · have hlt : sqrt t < 1 := by simpa using Real.sqrt_lt_sqrt ht0.le ht.2
    exact sub_pos.mpr ((one_lt_div (sqrt_pos.mpr ht0)).mpr hlt)

end
end MuonOutlier.ContinuumZero
