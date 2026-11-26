import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Determinant-weighted comparison of the tilted spectrum and the target
diagonal. All vectors have the finite Euclidean norm. -/
namespace MuonOutlier.QuadraticSmallBall
open Real WithLp
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

def length (a : ι → ℝ) : ℝ := ‖toLp 2 a‖

theorem length_eq (a : ι → ℝ) : length a = sqrt (∑ i, (a i)^2) := by
  unfold length
  rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 a), Real.sqrt_sq (norm_nonneg _)]

theorem length_le_sum_abs (a : ι → ℝ) : length a ≤ ∑ i, |a i| := by
  rw [length_eq]
  apply (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩)
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => |a i|) (fun i _ => abs_nonneg _)

private theorem sum_abs_product (a b c : ι → ℝ)
    (hx : ∀ i, 0 < 1+a i) (hy : ∀ i, c i = a i + (1+a i)*b i)
    (hzero : ∑ i, a i*b i = 0) :
    (∑ i, |a i*b i|) ≤ 2*length c*length b := by
  have hterm (i) : |a i * b i| + a i*b i ≤ 2*(|c i| * |b i|) := by
    rcases le_or_gt 0 (a i*b i) with hp | hn
    · rw [abs_of_nonneg hp]
      rcases (mul_nonneg_iff.mp hp) with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · have hc : a i ≤ c i := by rw [hy]; linarith [mul_nonneg (hx i).le hb]
        rw [abs_of_nonneg hb, abs_of_nonneg (ha.trans hc)]
        nlinarith [mul_le_mul_of_nonneg_right hc hb]
      · have hc : c i ≤ a i := by rw [hy]; linarith [mul_nonpos_of_nonneg_of_nonpos (hx i).le hb]
        rw [abs_of_nonpos hb, abs_of_nonpos (hc.trans ha)]
        nlinarith [mul_le_mul_of_nonpos_right hc hb]
    · rw [abs_of_neg hn]
      nlinarith [mul_nonneg (abs_nonneg (c i)) (abs_nonneg (b i))]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, hzero, add_zero, ← Finset.mul_sum] at h
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
    (fun i => |c i|) (fun i => |b i|)
  simp only [sq_abs, ← length_eq] at hcs
  linarith

/-- Centering makes the signed products cancel, so their absolute sum can be
controlled using only the products with matching signs. -/
theorem compare_lengths (a b c : ι → ℝ) (hx : ∀ i, 0 < 1+a i)
    (hy : ∀ i, c i = a i+(1+a i)*b i) (hzero : ∑ i, a i*b i = 0) :
    length a ≤ length c + length b + 2*length c*length b := by
  let w := fun i => a i*b i
  have he : toLp 2 a = (toLp 2 c - toLp 2 b) - toLp 2 w := by
    ext i
    change a i = c i-b i-a i*b i
    rw [hy]
    ring
  have hl := norm_sub_le (toLp 2 c - toLp 2 b) (toLp 2 w)
  rw [← he] at hl
  have h3 := (length_le_sum_abs w).trans (sum_abs_product a b c hx hy hzero)
  change ‖toLp 2 w‖ ≤ _ at h3
  unfold length at *
  linarith [norm_sub_le (toLp 2 c) (toLp 2 b)]

/-- A trace-normalized positive vector has a uniformly bounded Euclidean
deviation after multiplication by the square root of its determinant. -/
theorem weighted_deviation (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (hs : ∑ i, v i = Fintype.card ι) :
    sqrt (∏ i, v i) ≤ 1 ∧ sqrt (∏ i, v i) * length (fun i => v i-1) ≤ 3 := by
  let u := fun i => sqrt (v i)-1
  let J := -(∑ i, log (v i))
  have hu (i) : (u i)^2 = v i-2*sqrt (v i)+1 := by
    dsimp [u]
    nlinarith [Real.sq_sqrt (hv i).le]
  have hj (i) : log (v i) ≤ 2*(sqrt (v i)-1) := by
    have h := Real.log_le_sub_one_of_pos (sqrt_pos.mpr (hv i))
    rw [Real.log_sqrt (hv i).le] at h
    linarith
  have hJ : (∑ i, (u i)^2) ≤ J := by
    have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i)
    simp only [hu, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hm ⊢
    dsimp [J]
    linarith
  have hj0 : 0 ≤ J := (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (u i))).trans hJ
  have hd : sqrt (∏ i, v i) = exp (-J/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_log (Finset.prod_pos (s := Finset.univ) (fun i _ => hv i)),
      ← Real.exp_mul, Real.log_prod (fun i _ => (hv i).ne')]
    congr 1
    dsimp [J]
    ring
  rw [hd]
  refine ⟨Real.exp_le_one_iff.mpr (by linarith), ?_⟩
  let b := fun i => v i-1
  have heq : toLp 2 b = (2:ℝ) • (toLp 2 u) + toLp 2 (fun i => (u i)^2) := by
    ext i
    change v i-1 = 2*(u i)+(u i)^2
    rw [hu]
    dsimp [u]
    ring
  have hl : length b ≤ 2*length u + ∑ i, (u i)^2 := by
    have he := norm_add_le ((2:ℝ) • (toLp 2 u)) (toLp 2 (fun i => (u i)^2))
    rw [← heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at he
    have hsum := length_le_sum_abs (fun i => (u i)^2)
    simp only [abs_pow, sq_abs] at hsum
    unfold length at hsum ⊢
    linarith
  have hlen : length u ≤ sqrt J := by rw [length_eq]; exact sqrt_le_sqrt hJ
  have hr : length b ≤ 3*(1+J/2) := by
    nlinarith [Real.sq_sqrt hj0, sq_nonneg (sqrt J-2)]
  change exp (-J/2)*length b ≤ 3
  rw [show -J/2 = -(J/2) by ring, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (exp_pos _)]
  linarith [Real.add_one_le_exp (J/2)]

/-- For positive covariance eigenvalues x and rotated target diagonal y,
the determinant of the relative target controls the tilt deviation. -/
theorem relative_correction (x y : ι → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hsx : ∑ i, x i = Fintype.card ι) (hsy : ∑ i, y i = Fintype.card ι)
    (hsv : ∑ i, y i/x i = Fintype.card ι) :
    let v := fun i => y i/x i
    sqrt (∏ i, v i) ≤ 1 ∧
    sqrt (∏ i, v i) * length (fun i => x i-1) ≤ 3 + 7 * length (fun i => y i-1) := by
  let a := fun i => x i-1
  let b := fun i => y i/x i-1
  let c := fun i => y i-1
  let v := fun i => y i/x i
  have hv i : 0 < v i := div_pos (hy i) (hx i)
  have had i : 0 < 1+a i := by dsimp [a]; linarith [hx i]
  have hrel i : c i = a i+(1+a i)*b i := by dsimp [a,b,c]; field_simp [(hx i).ne']; ring
  have hz (f : ι → ℝ) (hf : ∑ i, f i = Fintype.card ι) : (∑ i, (f i-1)) = 0 := by
    simp [Finset.sum_sub_distrib,hf]
  have hzero : ∑ i, a i * b i = 0 := by
    have he i : a i * b i = c i - a i - b i := by linarith [hrel i]
    simp_rw [he]
    simp only [Finset.sum_sub_distrib]
    rw [show (∑ i, c i)=0 from hz y hsy, show (∑ i, a i)=0 from hz x hsx,
      show (∑ i, b i)=0 from hz v hsv]
    ring
  obtain ⟨hw,hb⟩ := weighted_deviation v hv hsv
  have ha := compare_lengths a b c had hrel hzero
  let W := sqrt (∏ i, v i)
  change W ≤ 1 at hw
  change W * length b ≤ 3 at hb
  change W ≤ 1 ∧ W*length a ≤ 3+7*length c
  refine ⟨hw, ?_⟩
  have hw0 : 0 ≤ W := sqrt_nonneg _
  have hc : 0 ≤ length c := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left ha hw0, mul_le_mul_of_nonneg_right hw hc,
    mul_le_mul_of_nonneg_left hb hc]

end
end MuonOutlier.QuadraticSmallBall

