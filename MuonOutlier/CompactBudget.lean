import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic

/-! A sequential uniformity criterion on a compact interval. The limit
function need not be assumed continuous: the diagonal hypothesis forces
the required continuity on the interval. -/
namespace MuonOutlier.CompactBudget
open Set Filter Metric
open scoped Topology BigOperators
noncomputable section

theorem reindex {U : ℕ→ℝ→ℝ} {f : ℝ→ℝ} {K : Set ℝ}
    (h : ∀ (x : ℕ→ℝ) (b : ℝ), b∈K → (∀ n,x n∈K) →
      Tendsto x atTop (𝓝 b) → Tendsto (fun n=>U n (x n)) atTop (𝓝 (f b)))
    (k : ℕ→ℕ) (hk : StrictMono k) (x : ℕ→ℝ) {b : ℝ} (hb : b∈K)
    (hx : ∀ j,x j∈K) (ht : Tendsto x atTop (𝓝 b)) :
    Tendsto (fun j=>U (k j) (x j)) atTop (𝓝 (f b)) := by
  classical
  let y := fun n=>if he : ∃ j,k j=n then x he.choose else b
  have hsame j : y (k j)=x j := by
    dsimp only [y]
    rw [dite_eq_left ⟨j,rfl⟩]
    congr 1
    exact hk.injective (Classical.choose_spec (show ∃ i,k i=k j from ⟨_,rfl⟩))
  have hy (n) : y n∈K := by dsimp only [y];split_ifs;exacts [hx _,hb]
  have hy' : Tendsto y atTop (𝓝 b) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨k N,fun n hn=>?_⟩
    dsimp only [y]
    split_ifs with he
    · exact hN _ (hk.le_iff_le.mp (he.choose_spec.symm ▸ hn))
    · simpa using hε
  simpa only [Function.comp_def,hsame] using (h y b hb hy hy').comp hk.tendsto_atTop

theorem uniform {U : ℕ→ℝ→ℝ} {f : ℝ→ℝ} {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ (x : ℕ→ℝ) (b : ℝ), b∈K → (∀ n,x n∈K) →
      Tendsto x atTop (𝓝 b) → Tendsto (fun n=>U n (x n)) atTop (𝓝 (f b))) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ b∈K, |U n b-f b|<ε := by
  intro ε hε
  by_contra bad
  obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  push Not at hbad
  choose x hx herr using hbad
  obtain ⟨b,hb,w,hw,ht⟩ := hK.tendsto_subseq hx
  let y := x ∘ w
  have hy (i) : y i∈K := hx _
  have H := reindex h (k ∘ w) (hk.comp hw) y hb hy ht
  have fixed (i : ℕ) : ∀ᶠ j in atTop, |U j (y i)-f (y i)|<ε/3 := by
    have hh := h (fun _=>y i) (y i) (hy i) (fun _=>hy i) tendsto_const_nhds
    exact (Metric.tendsto_nhds.mp hh (ε/3) (by linarith))
  obtain ⟨N,hN⟩ : ∃ N : ℕ→ℕ, ∀ i, ∀ j≥N i, |U j (y i)-f (y i)|<ε/3 := by
    choose N hN using fun i=>eventually_atTop.mp (fixed i)
    exact ⟨N,hN⟩
  let ψ := fun i=> i + ∑ t ∈ Finset.range (i+1),N t
  have hm : StrictMono ψ := by
    apply strictMono_nat_of_lt_succ
    intro i
    dsimp [ψ]
    rw [Finset.sum_range_succ (n:=i+1)]
    omega
  have hge (i) : N i ≤ ψ i := by
    dsimp [ψ]
    rw [Finset.sum_range_succ]
    omega
  have H' := reindex h ψ hm y hb hy ht
  have ha := Metric.tendsto_nhds.mp H (ε/3) (by linarith)
  have ha' := Metric.tendsto_nhds.mp H' (ε/3) (by linarith)
  obtain ⟨j,hj,hj'⟩ := (ha.and ha').exists
  have hlast := hN j (ψ j) (hge j)
  have hwrong := herr (w j)
  change ε≤|U ((k ∘ w) j) (y j)-f (y j)| at hwrong
  change |U ((k ∘ w) j) (y j)-f b| < ε/3 at hj
  change |U (ψ j) (y j)-f b| < ε/3 at hj'
  linarith [abs_sub_le (U ((k ∘ w) j) (y j)) (f b) (f (y j)),
    abs_sub_le (f b) (U (ψ j) (y j)) (f (y j)),abs_sub_comm (f b) (U (ψ j) (y j))]

end
end MuonOutlier.CompactBudget
