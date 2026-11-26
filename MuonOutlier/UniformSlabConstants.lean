import MuonOutlier.UniformSlabPath
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two explicit constants in the uniform determinant correction. -/
namespace MuonOutlier.UniformSlab
open Real
open scoped BigOperators
noncomputable section

theorem trace_product {ι : Type*} [Fintype ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (hs : ∑ i, v i = Fintype.card ι) (i : ι) : ∏ j, v j ≤ exp 1*v i := by
  classical
  let A := Finset.univ.erase i
  have ht : ∑ j, (v j-1) = 0 := by
    simp [Finset.sum_sub_distrib, hs]
  have hh := Finset.sum_erase_add Finset.univ (fun j => v j-1) (Finset.mem_univ i)
  change (∑ j ∈ A, (v j-1)) + (v i-1) = _ at hh
  rw [ht] at hh
  have hx : ∏ j ∈ A, v j ≤ exp (∑ j ∈ A, (v j-1)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun j _ => (hv j).le)
    intro j _
    linarith [Real.add_one_le_exp (v j-1)]
  rw [← Finset.prod_erase_mul Finset.univ v (Finset.mem_univ i)]
  exact mul_le_mul_of_nonneg_right (hx.trans (exp_le_exp.mpr (by linarith [hv i]))) (hv i).le

theorem uniform_constants {N M L V : ℝ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hL : 1 ≤ L) (hLN : L ≤ N)
    (hv : 0 ≤ V) (hv1 : V ≤ 1) (hvL : V^2*L ≤ exp 1*M) :
    let q := 60 * exp 1 * V * (1+(π/2)/area * sqrt (L*(N+2)))
    q ≤ 500*N ∧ q ≤ 800*sqrt (N*M) := by
  let c := (π/2)/area
  have ha : 0 < area := by linarith [area_lower]
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc : c ≤ 1.63 := (div_le_iff₀ ha).mpr (by linarith [pi_lt_d4,area_lower])
  have he : 60*exp 1 ≤ 165 := by linarith [Real.exp_one_lt_d9]
  have hT : 0 ≤ L*(N+2) := mul_nonneg (by linarith) (by linarith)
  let t := sqrt (L*(N+2))
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have hts : t^2=L*(N+2) := Real.sq_sqrt hT
  have ht : t ≤ 1.42*N := by
    have hx := mul_le_mul_of_nonneg_right hLN (by linarith : 0 ≤ N+2)
    have hn := mul_nonneg (show 0 ≤ N-2 by linarith) (show 0 ≤ N by linarith)
    nlinarith [sq_nonneg (t-1.42*N)]
  let r := sqrt (N*M)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hrs : r^2=N*M := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hr : 1 ≤ r := by
    have hnm : 1 ≤ N*M := one_le_mul_of_one_le_of_one_le (by linarith) hM
    nlinarith [sq_nonneg (r-1), mul_nonneg hr0 (show 0 ≤ 1+r by linarith)]
  have hvt : V*t ≤ (1.42*1.66)*r := by
    have hx := mul_le_mul_of_nonneg_right hvL (by linarith : 0 ≤ N+2)
    have hy := mul_le_mul_of_nonneg_right (show exp 1 ≤ 2.75 by linarith) (mul_nonneg (by linarith : 0 ≤ M) (by linarith : 0 ≤ N+2))
    have hz := mul_le_mul_of_nonneg_right (show N+2 ≤ 2*N by linarith) (by linarith : 0 ≤ M)
    have hvts : (V*t)^2 = V^2*(L*(N+2)) := by rw [mul_pow, hts]
    apply (sq_le_sq₀ (mul_nonneg hv ht0) (mul_nonneg (by norm_num) hr0)).mp
    rw [hvts,mul_pow,hrs]
    nlinarith [mul_nonneg (show 0 ≤ N by linarith) (show 0 ≤ M by linarith)]
  have hq : 60*exp 1*V*(1+c*t) ≤ 165*(V+c*(V*t)) := by
    have h := mul_le_mul_of_nonneg_right he (mul_nonneg hv (by positivity : 0 ≤ 1+c*t))
    calc
      _ = 60*exp 1*(V*(1+c*t)) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  change _ ≤ 500*N ∧ _ ≤ 800*r
  constructor
  · apply hq.trans
    have hvt1 := (mul_le_mul_of_nonneg_right hv1 ht0).trans (show 1*t ≤ 1.42*N by simpa using ht)
    have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg hv ht0)
    linarith
  · apply hq.trans
    have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg hv ht0)
    linarith

end
end MuonOutlier.UniformSlab
