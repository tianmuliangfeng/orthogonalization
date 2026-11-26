import MuonOutlier.DirectionalBlockValues

/-! Perturbation bound for each limiting value and for the free-minus-ray gap. -/
namespace MuonOutlier.DirectionalBlock
open Set BlockDual GaussianOptimum
open scoped BigOperators
noncomputable section
variable {J : Type*} [Fintype J]

theorem value_reduction {K D : Set (J → ℝ)} {θ k : J → ℝ} {ε : ℝ}
    (hD : ScaleClass D) (hθ : ∀ i, 0 < θ i) (htyp : θ ∈ K)
    (hε : 0 ≤ ε) (hk0 : ∀ i, 0 ≤ k i) (hkcap : ∀ i, k i ≤ ε * θ i) (s : J → ℝ) :
    limitValue s (fun _ => 0) K D - limitValue s k K D ∈ Icc 0 (ε/2) := by
  have hzero := attained hD hθ htyp s (fun _ => 0)
  have hpert := attained hD hθ htyp s k
  have hformula (x : J → ℝ) : objective s (fun _ => 0) x = gain s x := by
    simp [objective,gain]
  obtain ⟨y,hy,hymax⟩ := hpert.1
  obtain ⟨x,hx,hxmax⟩ := hzero.1
  constructor
  · have h := hzero.2 ⟨y,hy,rfl⟩
    rw [hformula] at h
    rw [← hymax, objective_eq]
    have hc : 0 ≤ charge k y := Finset.sum_nonneg (fun i _ =>
      div_nonneg (mul_nonneg (hk0 i) (sq_nonneg _)) (by norm_num) )
    linarith only [h,hc]
  · have h := hpert.2 ⟨x,hx,rfl⟩
    have hc : charge k x ≤ ε/2 := by
      have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
        mul_le_mul_of_nonneg_right (hkcap i) (sq_nonneg (x i)))
      have hene := mul_le_mul_of_nonneg_left (hx.2.2 θ htyp) hε
      change ε* (∑ i, θ i*x i^2) ≤ ε*1 at hene
      simp only [mul_assoc,← Finset.mul_sum] at hsum
      unfold charge
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      linarith only [hsum,hene]
    rw [objective_eq] at h
    rw [← hxmax,hformula]
    linarith only [h,hc]

theorem gap_reduction {K : Set (J → ℝ)} {θ k : J → ℝ} {ε : ℝ}
    (hθ : ∀ i, 0 < θ i) (htyp : θ ∈ K) (hε : 0 ≤ ε)
    (hk0 : ∀ i, 0 ≤ k i) (hkcap : ∀ i, k i ≤ ε*θ i) (s : J → ℝ) :
    |(limitValue s k K univ - limitValue s k K common) -
      (limitValue s (fun _ => 0) K univ - limitValue s (fun _ => 0) K common)| ≤ ε/2 := by
  have hf := value_reduction scaleClass_univ hθ htyp hε hk0 hkcap s
  have hr := value_reduction scaleClass_common hθ htyp hε hk0 hkcap s
  exact abs_le.mpr ⟨by linarith [hf.2,hr.1], by linarith [hf.1,hr.2]⟩

end
end MuonOutlier.DirectionalBlock
