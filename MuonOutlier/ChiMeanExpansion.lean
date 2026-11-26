import MuonOutlier.ModerateUpper
import Mathlib.Analysis.Asymptotics.Lemmas

/-! A two-step gamma recursion controls the chi mean to second order. -/
namespace MuonOutlier.ChiMeanExpansion
open Real Filter MatchedMatrix Asymptotics
open scoped Topology Asymptotics
noncomputable section

def low (x : ℝ) := 1-1/(2*x)
def high (x : ℝ) := low x+1/x^2
def factor (x : ℝ) := (x+1)^2/(x*(x+2))

theorem recurrence {n : ℕ} (hn : 0<n) :
    (meanRadius (n+2))^2 = factor n*(meanRadius n)^2 := by
  have hp : (0:ℝ)<n := Nat.cast_pos.mpr hn
  rw [meanRadius_gamma (by omega : 0<n+2),meanRadius_gamma hn]
  push_cast
  rw [show ((n:ℝ)+2+1)/2 = ((n:ℝ)+1)/2+1 by ring,
    show ((n:ℝ)+2)/2=(n:ℝ)/2+1 by ring,
    Gamma_add_one (by positivity : ((n:ℝ)+1)/2 ≠ 0),Gamma_add_one (by positivity : (n:ℝ)/2≠0)]
  simp only [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤2/((n:ℝ)+2)),Real.sq_sqrt (by positivity : 0≤2/(n:ℝ)),factor]
  field_simp

theorem comparison_step {x : ℝ} (hx : 0<x) :
    low x * factor x ≤ low (x+2) ∧ high (x+2) ≤ high x * factor x := by
  constructor <;> simp only [high,low,factor] <;> field_simp <;> nlinarith [sq_nonneg x]

theorem profiles_limit :
    Tendsto (fun n:ℕ => low n) atTop (𝓝 1) ∧ Tendsto (fun n:ℕ => high n) atTop (𝓝 1) := by
  have hi : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n:ℕ => low n) atTop (𝓝 1) := by
    simpa [low,one_div,mul_inv_rev,mul_comm] using (tendsto_const_nhds (x:=(1:ℝ))).sub (hi.mul_const (2:ℝ)⁻¹)
  refine ⟨hlow,?_⟩
  simpa [high,one_div,inv_pow] using hlow.add (hi.pow 2)

theorem mean_sq_bounds {n : ℕ} (hn : 0<n) : low n ≤ (meanRadius n)^2 ∧ (meanRadius n)^2 ≤ high n := by
  let idx (j:ℕ) := n+2*j
  let s (j:ℕ) := (meanRadius (idx j))^2
  have hi : Tendsto idx atTop atTop := tendsto_atTop.mpr fun w => (eventually_ge_atTop w).mono fun j hj => by dsimp [idx]; omega
  have hp (j) : 0 < s j := sq_pos_of_pos (Moderate.radius_pos (by dsimp [idx]; omega))
  have he (j) : s (j+1) = factor (idx j)*s j := by
    unfold s
    rw [show idx (j+1)=idx j+2 by dsimp [idx]; omega, recurrence (by dsimp [idx]; omega)]
  have hs : Tendsto s atTop (𝓝 1) := by
    have h : Tendsto meanRadius atTop (𝓝 1) := RadialMoments.gaussian_mean_tendsto
    simpa only [s,Function.comp_def,one_pow] using (h.comp hi).pow 2
  have hLo : Monotone (fun j => low (idx j)/s j) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [div_le_div_iff₀ (hp j) (hp (j+1)),he]
    have ht := comparison_step (x:=(idx j:ℝ)) (Nat.cast_pos.mpr (by unfold idx; omega))
    have hcast : (idx (j+1):ℝ)=(idx j:ℝ)+2 := by exact_mod_cast (show idx (j+1)=idx j+2 by unfold idx; omega)
    rw [hcast,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.1 (hp j).le
  have hHi : Antitone (fun j => high (idx j)/s j) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [div_le_div_iff₀ (hp (j+1)) (hp j),he]
    have ht := comparison_step (x:=(idx j:ℝ)) (Nat.cast_pos.mpr (by unfold idx; omega))
    have hcast : (idx (j+1):ℝ)=(idx j:ℝ)+2 := by exact_mod_cast (show idx (j+1)=idx j+2 by unfold idx; omega)
    rw [hcast,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.2 (hp j).le
  have h1 := hLo.ge_of_tendsto ((profiles_limit.1.comp hi).div hs one_ne_zero) 0
  have h2 := hHi.le_of_tendsto ((profiles_limit.2.comp hi).div hs one_ne_zero) 0
  simp only [one_div_one] at h1 h2
  have hL := (div_le_iff₀ (hp 0)).mp h1
  have hU := (le_div_iff₀ (hp 0)).mp h2
  simpa [s,idx] using And.intro hL hU

theorem chi_mean_expansion :
    (fun n : ℕ => meanRadius n - (1-1/(4*(n:ℝ)))) =O[atTop] (fun n : ℕ => 1/(n:ℝ)^2) := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hpos : 0<n := by omega
  have hx : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by linarith
  obtain ⟨hL,hU⟩ := mean_sq_bounds hpos
  have hmean := Moderate.radius_pos hpos
  let a := 1-1/(4*(n:ℝ))
  have ha : 1/2 ≤ a := by unfold a; field_simp; linarith
  have hsq : a^2 = low n + 1/(16*(n:ℝ)^2) := by unfold a low; ring
  have hdiff : |(meanRadius n)^2-a^2| ≤ 1/(n:ℝ)^2 := by
    rw [abs_le]
    unfold high at hU
    have ht : 1/(16*(n:ℝ)^2) ≤ 1/(n:ℝ)^2 := by field_simp; nlinarith [sq_pos_of_pos hp]
    constructor <;> linarith [show 0≤1/(16*(n:ℝ)^2) by positivity]
  have hprod : |meanRadius n-a| * (meanRadius n+a) ≤ 1/(n:ℝ)^2 := by
    rw [←abs_of_nonneg (show 0≤meanRadius n+a by linarith),←abs_mul]
    convert hdiff using 2 <;> ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(n:ℝ)^2)]
  change |meanRadius n-a| ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (show 1/2≤meanRadius n+a by linarith) (abs_nonneg (meanRadius n-a))]

end
end MuonOutlier.ChiMeanExpansion
