import Mathlib.Analysis.Convex.Jensen
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-! A finite symmetrization argument used by the unrestricted one-step
objectives. Coordinate sign flips remove off-diagonal entries, then
permutations within each block equalize its diagonal. -/
namespace MuonOutlier.BlockSymmetry
open Set
noncomputable section
variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

abbrev Square (ι : Type*) := ι → ι → ℝ
def sign (p i : ι) : ℝ := if i=p then -1 else 1
def signConj (p : ι) (A : Square ι) : Square ι := fun i j => sign p i * sign p j * A i j
def permConj (π : Equiv.Perm ι) (A : Square ι) : Square ι := fun i j => A (π i) (π j)
def diagBy (tag : ι → J) (d : J → ℝ) : Square ι := fun i j => if i=j then d (tag i) else 0

def preserve (tag : ι → J) : Subgroup (Equiv.Perm ι) where
  carrier := {π | ∀ i, tag (π i) = tag i}
  one_mem' := fun _ => rfl
  mul_mem' := fun ha hb i => (ha _).trans (hb i)
  inv_mem' := by
    intro a ha i
    simpa using (ha (a.symm i)).symm

omit [Fintype ι] in
theorem swap_mem {tag : ι → J} {i j : ι} (h : tag i = tag j) :
    Equiv.swap i j ∈ preserve tag := by
  intro k
  by_cases hki : k=i
  · subst k
    simpa using h.symm
  by_cases hkj : k=j
  · subst k
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- A midpoint of the original matrix and its sign conjugate preserves
the diagonal and annihilates the off-diagonal entries in row p. -/
def pinch (p : ι) (A : Square ι) : Square ι := (1/2:ℝ) • A + (1/2:ℝ) • signConj p A

theorem diagonal_reduction (loss : Square ι → ℝ) (hc : ConvexOn ℝ univ loss)
    (hs : ∀ p A, loss (signConj p A) = loss A) (A : Square ι) :
    loss (diagBy id (fun i => A i i)) ≤ loss A := by
  have step (p : ι) (M : Square ι) : loss (pinch p M) ≤ loss M := by
    have h := hc.2 (mem_univ M) (mem_univ (signConj p M))
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
    rw [hs] at h
    change loss (pinch p M) ≤ (1/2:ℝ) * loss M + (1/2:ℝ) * loss M at h
    linarith
  have build (s : Finset ι) : ∃ M : Square ι, loss M ≤ loss A ∧
      (∀ i, M i i = A i i) ∧ (∀ i ∈ s, ∀ j, i ≠ j → M i j = 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A, le_rfl, fun _ => rfl, by simp⟩
    | insert p s _ ih =>
      obtain ⟨M,hl,hd,hz⟩ := ih
      refine ⟨pinch p M, (step p M).trans hl, ?_, ?_⟩
      · intro i
        by_cases h : i=p <;> simp [pinch, signConj,sign,h,hd,Pi.smul_apply,smul_eq_mul] <;> ring
      · intro i hi j hij
        rcases Finset.mem_insert.mp hi with rfl | hin
        · simp [pinch,signConj,sign,hij.symm,Pi.smul_apply,smul_eq_mul]
        · simp [pinch,signConj,hz i hin j hij,Pi.smul_apply]
  obtain ⟨M,hl,hd,hz⟩ := build Finset.univ
  convert hl using 2
  funext i j
  by_cases h : i=j
  · subst j; simp [diagBy,hd]
  · simp [diagBy,h,hz i (Finset.mem_univ i) j h]

/-- Average over the finite group of all block-preserving permutations.
The resulting diagonal is constant on every nonempty fiber of tag. -/
theorem permutation_reduction (tag : ι → J) (loss : Square ι → ℝ) (hc : ConvexOn ℝ univ loss)
    (hp : ∀ π : Equiv.Perm ι, (∀ i, tag (π i) = tag i) → ∀ A, loss (permConj π A) = loss A)
    (a : ι → ℝ) : ∃ d, loss (diagBy tag d) ≤ loss (diagBy id a) := by
  classical
  let G := preserve tag
  let : Fintype G := Fintype.ofFinite G
  let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have hw : 0 ≤ w := by positivity
  have hsum : (∑ _ : G, w) = 1 := by simp [w, nsmul_eq_mul, Fintype.card_ne_zero]
  let A := diagBy id a
  let M := ∑ g : G, w • permConj g.val A
  have hl : loss M ≤ loss A := by
    have h := hc.map_sum_le (t:=Finset.univ) (w:=fun _ : G => w) (p:=fun g => permConj g.val A)
      (fun _ _ => hw) hsum (fun _ _ => mem_univ _)
    simp only [fun g : G => hp g.val g.property A, smul_eq_mul, ← Finset.sum_mul,hsum,one_mul] at h
    exact h
  have hoff {i j : ι} (hij : i ≠ j) : M i j = 0 := by
    simp [M, Finset.sum_apply, permConj, A, diagBy, hij, Pi.smul_apply]
  have hdiag i : M i i = ∑ g : G, w * a (g.val i) := by
    simp [M,Finset.sum_apply,permConj,A,diagBy,Pi.smul_apply]
  have heq i j (hij : tag i = tag j) : M i i = M j j := by
    let k : G := ⟨Equiv.swap i j, swap_mem hij⟩
    have h := Equiv.sum_comp (Equiv.mulRight k) (fun g : G => w * a (g.val i))
    have hki : k.val i = j := Equiv.swap_apply_left _ _
    rw [hdiag, hdiag]
    simpa only [Equiv.coe_mulRight, Subgroup.coe_mul, Equiv.Perm.mul_apply,hki] using h.symm
  let d (j : J) := if h : ∃ i, tag i = j then M h.choose h.choose else 0
  have hM : diagBy tag d = M := by
    funext i j
    by_cases hij : i=j
    · subst j
      have hex : ∃ k, tag k = tag i := ⟨i,rfl⟩
      simpa [diagBy,d,hex] using heq hex.choose i hex.choose_spec
    · simp [diagBy,hij,hoff hij]
  exact ⟨d, hM ▸ hl⟩

/-- A convex matrix loss with the two specified finite symmetries admits
an aligned block-scalar competitor to every square matrix. -/
theorem reduce_to_blocks (tag : ι → J) (loss : Square ι → ℝ) (hc : ConvexOn ℝ univ loss)
    (hs : ∀ p A, loss (signConj p A) = loss A)
    (hp : ∀ π : Equiv.Perm ι, (∀ i, tag (π i) = tag i) → ∀ A, loss (permConj π A) = loss A)
    (A : Square ι) : ∃ d, loss (diagBy tag d) ≤ loss A := by
  obtain ⟨d,hd⟩ := permutation_reduction tag loss hc hp (fun i => A i i)
  exact ⟨d, hd.trans (diagonal_reduction loss hc hs A)⟩

end
end MuonOutlier.BlockSymmetry
