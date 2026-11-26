import MuonOutlier.QuadraticIntervalSlices

/-! Unit-interval bounds for the tilted residual after extracting a dominant coefficient. -/
namespace MuonOutlier.QuadraticInterval
open Set Real MeasureTheory
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem tilted_residual_interval (a : ι → ℝ) (j : ι) (b : ι → ℝ) {r : ℝ}
    (hr : 16 < r) (haj : r/4 ≤ a j) (hbj : b j=0) (hba : ∀ i, i≠j → b i=a i)
    (hmin : ∀ i, -1 ≤ a i) (hs : ∑ i, (b i)^2 = r^2) (v : ℝ) :
    let t := 1/(8*r)
    let k := fun i => (sqrt (1-2*t*b i))⁻¹
    let c := fun i => a i*(k i)^2
    (normals ι).real {g | raw c g ∈ Icc v (v+1)} ≤ 10/r := by
  classical
  let t := 1/(8*r)
  let D := fun i => 1-2*t*b i
  let c := fun i => a i*((sqrt (D i))⁻¹)^2
  have hr0 : 0 < r := by linarith
  have hb (i) : |b i| ≤ r := by
    have h := Finset.single_le_sum (f := fun i => (b i)^2) (fun i _ => sq_nonneg (b i)) (Finset.mem_univ i)
    rw [hs] at h
    nlinarith [sq_abs (b i),abs_nonneg (b i)]
  have hDb (i) : 3/4 ≤ D i ∧ D i ≤ 5/4 := by
    have h := abs_le.mp (hb i)
    unfold D t
    constructor <;> field_simp <;> linarith [h.1,h.2]
  have hD0 (i) : 0 < D i := by linarith [(hDb i).1]
  have hc (i) : c i = a i / D i := by
    simp [c,inv_pow,Real.sq_sqrt (hD0 i).le,div_eq_mul_inv]
  have hcj : c j = a j := by simp [hc,D,hbj]
  change (normals ι).real {g | raw c g ∈ Icc v (v+1)} ≤ 10/r
  by_cases hbig : ∃ i, i≠j ∧ r/8 ≤ a i
  · obtain ⟨i, hij, hi⟩ := hbig
    let S : Finset ι := {i,j}
    have hci : r/8 ≤ c i := by
      rw [hc,le_div_iff₀ (hD0 i)]
      have hdi : D i ≤ 1 := by
        unfold D t
        rw [hba i hij]
        have : 0 ≤ a i := by linarith
        exact sub_le_self _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hdi hr0.le]
    apply add_remaining (fun l => l ∈ S) c (by positivity) _ v
    intro w
    have hcard : Fintype.card {l // l ∈ S} = 2 := by
      change Fintype.card ↥S = 2
      rw [Fintype.card_coe]
      simp [S,hij]
    have hall (l : {l // l ∈ S}) : r/8 ≤ c l.val := by
      have h : l.val=i ∨ l.val=j := by simpa only [S,Finset.mem_insert,Finset.mem_singleton] using l.property
      rcases h with h|h
      · rwa [h]
      · rw [h,hcj]; linarith
    have H := two_positive_interval hcard (by linarith : 0 < r/8) hall w
    have hinst : (Finset.Subtype.fintype S) = (Subtype.fintype (fun l => l ∈ S)) := Subsingleton.elim _ _
    rw [hinst] at H
    exact H.trans (calc 1/(r/8) = 8/r := by ring
                        _ ≤ 10/r := div_le_div_of_nonneg_right (by norm_num) hr0.le)
  · push Not at hbig
    let I := {i : ι // i≠j}
    have hbsmall (i : I) : |b i.val| ≤ r/8 := by
      rw [hba i.val i.property, abs_le]
      exact ⟨by linarith [hmin i.val],(hbig i.val i.property).le⟩
    have hsmall (i : I) : |c i.val| ≤ r/6 := by
      rw [hc,abs_div,abs_of_pos (hD0 _),le_div_iff₀ (show (0:ℝ)<6 by norm_num)]
      rw [div_mul_eq_mul_div,div_le_iff₀ (hD0 _), ← hba i.val i.property]
      nlinarith [hbsmall i, mul_le_mul_of_nonneg_right (hDb i.val).1 hr0.le]
    have hlo (i : I) : 4/5*|b i.val| ≤ |c i.val| := by
      rw [hc,abs_div,abs_of_pos (hD0 _),le_div_iff₀ (hD0 _),← hba i.val i.property]
      nlinarith [mul_le_mul_of_nonneg_left (hDb i.val).2 (abs_nonneg (b i.val))]
    let V := sqrt (∑ i : I, (c i.val)^2)
    have hVn : 0 ≤ V := sqrt_nonneg _
    have hVs : V^2 = ∑ i : I, (c i.val)^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsub : ∑ i : I, (b i.val)^2 = r^2 := by
      rw [← hs]
      have u := Fintype.sum_subtype_add_sum_subtype (fun l : ι => l≠j) (fun l => (b l)^2)
      have hz : ∑ i : {l : ι // ¬l≠j}, (b i.val)^2 = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have h : i.val=j := not_ne_iff.mp i.property
        simp [h,hbj]
      linarith
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ =>
      show (4/5:ℝ)^2*(b i.val)^2 ≤ (c i.val)^2 by
        nlinarith [sq_abs (b i.val),sq_abs (c i.val),
          mul_self_le_mul_self (mul_nonneg (by norm_num : 0 ≤ (4/5:ℝ)) (abs_nonneg (b i.val))) (hlo i)])
    rw [← Finset.mul_sum,hsub,← hVs] at hu
    have hV : 4*r/5 ≤ V := by nlinarith
    have hV0 : 0 < V := by linarith
    apply add_remaining (fun l => l≠j) c (by positivity) _ v
    intro w
    have h := spread_interval (a := fun i : I => c i.val) hV0 hVs.symm
      (fun i => (hsmall i).trans (by linarith : r/6 ≤ V/2)) w
    exact h.trans ((div_le_div_iff₀ hV0 hr0).mpr (by linarith))

end
end MuonOutlier.QuadraticInterval
