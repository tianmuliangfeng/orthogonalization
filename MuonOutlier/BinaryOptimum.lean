import MuonOutlier.TwoBlock
import MuonOutlier.BlockDual
import Mathlib.Tactic.FinCases

/-! The binary entropy endpoint, value and maximizing scales of E.2.
Coordinates refer to the same finite variational problem as E.1. -/
namespace MuonOutlier.TwoBlock

open Set BlockDual

/-- The upper root exists also at zero budget; the escalating trial point
is chosen so its second weighted logarithm pays the entire budget. -/
theorem upper_root {θ b : ℝ} (hθ : θ ∈ Ioo 0 1) (hb : 0 ≤ b) :
    ∃! t, t ∈ Ico θ 1 ∧ rate θ t = b := by
  let c := (2*b-θ*Real.log θ)/(1-θ)
  have hc' : 0 < 1-θ := sub_pos.mpr hθ.2
  have hlog := mul_nonpos_of_nonneg_of_nonpos hθ.1.le (Real.log_nonpos hθ.1.le hθ.2.le)
  have hc : 0 ≤ c := div_nonneg (by linarith) hc'.le
  let u := 1-(1-θ)*Real.exp (-c)
  have he : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)
  have hθu : θ ≤ u := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_left he hc'.le]
  have hu1 : u < 1 := by dsimp [u]; linarith [mul_pos hc' (Real.exp_pos (-c))]
  have hupos := hθ.1.trans_le hθu
  have hrest : 1-u=(1-θ)*Real.exp (-c) := by dsimp [u]; ring
  have hr : b ≤ rate θ u := by
    rw [rate, hrest, Real.log_mul hc'.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hprod : c*(1-θ)=2*b-θ*Real.log θ := (div_mul_cancel₀ _ hc'.ne')
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.1.le (Real.log_nonpos hupos.le hu1.le)]
  have hcont : ContinuousOn (rate θ) (Icc θ u) := fun t ht =>
    (rate_derivative (θ:=θ) ⟨hθ.1.trans_le ht.1, ht.2.trans_lt hu1⟩).continuousAt.continuousWithinAt
  have hzero : rate θ θ = 0 := by simp [rate]
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc hθu hcont (show b ∈ Icc (rate θ θ) (rate θ u) from ⟨hzero ▸ hb, hr⟩)
  have hti : t ∈ Ico θ 1 := ⟨ht.1,ht.2.trans_lt hu1⟩
  refine ⟨t, ⟨hti,heq⟩, ?_⟩
  rintro w ⟨hw,hw'⟩
  exact (rate_strict hθ).injOn hw hti (hw'.trans heq.symm)

def pair (t : ℝ) : Fin 2 → ℝ := ![t, 1-t]

theorem sum_pair (t : ℝ) : ∑ i, pair t i = 1 := by simp [pair, Fin.sum_univ_two]

theorem pair_pos {t : ℝ} (ht : t ∈ Ioo 0 1) : ∀ i, 0 < pair t i := by
  intro i
  fin_cases i
  · exact ht.1
  · exact sub_pos.mpr ht.2

theorem angular_rate_pair {θ t : ℝ} (hθ : θ ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    angularRate (pair θ) (pair t) = rate θ t := by
  rw [rate_eq hθ ht]
  simp [angularRate, pair, Fin.sum_univ_two]

theorem dual_pair (s t : ℝ) : dualSq (pair s) (pair t) = dual s t := by
  simp [dualSq, pair, Fin.sum_univ_two, dual]

theorem rate_set_pair {θ b : ℝ} (hθ : θ ∈ Ioo 0 1) :
    angularSet (pair θ) b = pair '' {t | t ∈ Ioo 0 1 ∧ rate θ t ≤ b} := by
  ext z
  constructor
  · rintro ⟨hz,hs,hr⟩
    rw [Fin.sum_univ_two] at hs
    have ht : z 0 ∈ Ioo 0 1 := ⟨hz 0, by linarith [hz 1]⟩
    have hrep : pair (z 0) = z := by
      funext i
      fin_cases i
      · rfl
      · change 1 - z 0 = z 1
        linarith
    refine ⟨z 0, ⟨ht, ?_⟩,hrep⟩
    rwa [← angular_rate_pair hθ ht,hrep]
  · rintro ⟨t,⟨ht,hr⟩,rfl⟩
    exact ⟨pair_pos ht, sum_pair t, (angular_rate_pair hθ ht).trans_le hr⟩

/-- Values, feasibility, and the scale ratio for every maximizer of the
actual two-block constrained objective in E.1. The upper root is unique. -/
theorem binary_optimum {θ s b : ℝ} (hθ : 0 < θ) (hθs : θ < s) (hs : s < 1) (hb : 0 ≤ b) :
    ∃ tb ∈ Ico θ 1, rate θ tb = b ∧ (∀ w ∈ Ico θ 1, rate θ w = b → w = tb) ∧
      let t := min tb s
      let v := Real.sqrt (s^2/t+(1-s)^2/(1-t))
      let K := angularSet (pair θ) b
      IsGreatest (gain (pair s) '' {y | Feasible K y}) v ∧
      (∀ y, Feasible K y → gain (pair s) y = v → y 0 / y 1 = s*(1-t)/(t*(1-s))) := by
  have hθ' : θ ∈ Ioo 0 1 := ⟨hθ,hθs.trans hs⟩
  have hs' : s ∈ Ioo 0 1 := ⟨hθ.trans hθs,hs⟩
  obtain ⟨tb,⟨htb,hroot⟩,hu⟩ := upper_root hθ' hb
  refine ⟨tb, htb, hroot, fun w hw hr => hu w ⟨hw,hr⟩, ?_⟩
  let t := min tb s
  let v := Real.sqrt (dual s t)
  have ht : t ∈ Ioo 0 1 := ⟨lt_min (hθ.trans_le htb.1) hs'.1, (min_le_right _ _).trans_lt hs⟩
  have hleast := least_gain hθ hθs hs htb hroot
  have hval : IsLeast ((fun w => Real.sqrt (dualSq (pair s) w)) '' angularSet (pair θ) b) v := by
    rw [rate_set_pair hθ', Set.image_image]
    simpa only [dual_pair] using hleast
  have hm : t ∈ Ico θ 1 := ⟨le_min htb.1 hθs.le,ht.2⟩
  have hin : pair t ∈ angularSet (pair θ) b := by
    rw [rate_set_pair hθ']
    exact ⟨t, ⟨ht, hroot ▸ (rate_strict hθ').monotoneOn hm htb (min_le_left _ _)⟩, rfl⟩
  obtain ⟨w,_,hleast',_,_,hmax,_⟩ :=
    angular_optimum (pair_pos hs') (sum_pair s) (pair_pos hθ') (sum_pair θ) hb
  have heq := hval.unique hleast'
  have hd : 0 < dual s t := by
    rw [dual_excess ht]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (sq_nonneg _) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)))
  have hv : 0 < v := Real.sqrt_pos.mpr hd
  have hsq : v^2 = dualSq (pair s) (pair t) := by rw [dual_pair]; exact Real.sq_sqrt hd.le
  have hgreat : IsGreatest (gain (pair s) '' {y | Feasible (angularSet (pair θ) b) y}) v := by
    rw [heq]
    exact hmax
  refine ⟨hgreat, ?_⟩
  intro y hy hyval
  have hy' := scales_of_equality (s:=pair s) (pair_pos ht) hv hsq (hy.2 _ hin) hyval
  rw [hy' 0,hy' 1]
  exact scale_ratio ht hs hv

end MuonOutlier.TwoBlock
