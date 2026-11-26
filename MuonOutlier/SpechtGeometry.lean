import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Normalizing a positive box by its trace gives the convex hull of the
normalized vertices. The weights of a mixture change under normalization. -/
namespace MuonOutlier.Specht
open Set
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

def mass (x : ι → ℝ) : ℝ := ∑ i, x i

def normalized (x : ι → ℝ) (i : ι) := x i / mass x

def corners (κ : ℝ) : Set (ι → ℝ) := Set.univ.pi (fun _ => {1,κ})

theorem convex_positive_cone {S : Set (ι → ℝ)} (h : Convex ℝ S) :
    Convex ℝ {x : ι → ℝ | 0 < mass x ∧ normalized x ∈ S} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0,hxS⟩ := hx
  obtain ⟨hy0,hyS⟩ := hy
  let d := a*mass x+b*mass y
  have hd : 0<d := by
    rcases ha.eq_or_lt with h0 | h0
    · dsimp only [d]
      rw [← h0,zero_mul,zero_add]; exact mul_pos (by linarith) hy0
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 hx0) (mul_nonneg hb hy0.le)
  have hmass : mass (a • x+b • y)=d := by
    simp only [mass,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]
  refine ⟨hmass ▸ hd,?_⟩
  have he : normalized (a • x+b • y) =
      (a*mass x/d) • normalized x+(b*mass y/d) • normalized y := by
    funext i
    simp only [normalized,hmass,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [hd.ne',hx0.ne',hy0.ne']
  rw [he]
  apply h hxS hyS (div_nonneg (mul_nonneg ha hx0.le) hd.le) (div_nonneg (mul_nonneg hb hy0.le) hd.le)
  rw [←add_div,div_self hd.ne']

theorem normalized_box [Nonempty ι] {κ : ℝ} (hκ : 1≤κ) (x : ι→ℝ)
    (hx : ∀ i,x i∈Icc 1 κ) :
    normalized x ∈ convexHull ℝ (normalized '' corners (ι:=ι) κ) := by
  have hmem : x ∈ convexHull ℝ (corners κ) := by
    apply mem_convexHull_pi
    intro i _
    simpa [convexHull_pair,segment_eq_Icc hκ] using hx i
  apply (convexHull_min (t:={w : ι→ℝ | 0<mass w ∧ normalized w ∈ convexHull ℝ (normalized '' corners κ)}) ?_
    (convex_positive_cone (convex_convexHull ℝ _)) hmem).2
  intro w hw
  constructor
  · apply Finset.sum_pos
    · intro i _
      have hi := hw i (Set.mem_univ i)
      rcases (Set.mem_insert_iff.mp hi) with h1 | h2
      · rw [h1]; exact zero_lt_one
      · rw [Set.mem_singleton_iff.mp h2]; exact zero_lt_one.trans_le hκ
    · exact Finset.univ_nonempty
  · exact subset_convexHull ℝ _ ⟨w,hw,rfl⟩

/-- Every admissible spectrum of trace one is a mixture of normalized
two-level spectra. Constant corner choices include the isotropic spectrum. -/
theorem spectrum_mem [Nonempty ι] {κ : ℝ} (hκ : 1≤κ) (levels : ι→ℝ)
    (hp : ∀ i,0<levels i) (htrace : ∑ i,levels i=1)
    (hratio : ∀ i j,levels i≤κ*levels j) :
    levels ∈ convexHull ℝ (normalized '' corners (ι:=ι) κ) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ levels Finset.univ_nonempty
  let x := fun i=>levels i/levels j
  have hx : ∀ i,x i∈Icc 1 κ := fun i=>
    ⟨(one_le_div (hp j)).mpr (hj i (Finset.mem_univ i)),(div_le_iff₀ (hp j)).mpr (hratio i j)⟩
  have he : normalized x=levels := by
    funext i
    simp [normalized,mass,x,← Finset.sum_div,htrace,(hp j).ne']
  exact he ▸ normalized_box hκ x hx

end
end MuonOutlier.Specht
