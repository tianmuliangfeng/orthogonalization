import MuonOutlier.SpechtCap
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Star.Real

/-! Finite-dimensional maximum in Theorem B.4, including condition number one. -/
namespace MuonOutlier.Specht
open Set MeasureTheory Moments SphereGain SphereRotation Matrix
open scoped BigOperators ENNReal NNReal
noncomputable section

def admissible (n : ℕ) (κ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {C | ∃ hC : C.PosDef,C.trace=1 ∧ ∀ i j,hC.isHermitian.eigenvalues i≤κ*hC.isHermitian.eigenvalues j}

def maxCap (n : ℕ) (κ : ℝ) := ⨆ C : admissible n κ,cap (uniformSphere n) (coords n) C.val

def cornerCap {n : ℕ} (κ : ℝ) (w : corners (ι:=Fin n) κ) :=
  cap (uniformSphere n) (coords n) (diagonal (normalized w.val))

theorem corner_admissible {n : ℕ} [NeZero n] {κ : ℝ} (hk : 1≤κ) (w : corners (ι:=Fin n) κ) :
    diagonal (normalized w.val)∈admissible n κ := by
  have hbox (i : Fin n) : 1≤w.val i ∧ w.val i≤κ := by
    have hw := w.property i (Set.mem_univ i)
    rcases (Set.mem_insert_iff.mp hw) with h | h
    · rw [h]; exact ⟨le_rfl,hk⟩
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨hk,le_rfl⟩
  have hp i := zero_lt_one.trans_le (hbox i).1
  have hm : 0<mass w.val := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hC : (diagonal (normalized w.val)).PosDef := PosDef.diagonal (fun i => div_pos (hp i) hm)
  refine ⟨hC,?_,?_⟩
  · rw [trace_diagonal]
    simp only [normalized,←Finset.sum_div]
    exact div_self hm.ne'
  · intro i j
    have hi := hC.isHermitian.eigenvalues_mem_spectrum_real i
    have hj := hC.isHermitian.eigenvalues_mem_spectrum_real j
    rw [spectrum_diagonal] at hi hj
    obtain ⟨k,hk'⟩ := hi
    obtain ⟨l,hl'⟩ := hj
    rw [←hk',←hl',normalized,normalized,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hm.le
    exact (hbox k).2.trans (by simpa using mul_le_mul_of_nonneg_left (hbox l).1 (zero_le_one.trans hk))

theorem maxCap_eq_corner {n : ℕ} [NeZero n] {κ : ℝ} (hk : 1≤κ) :
    maxCap n κ=⨆ w : corners (ι:=Fin n) κ,cornerCap κ w := by
  apply le_antisymm
  · apply iSup_le
    intro C
    obtain ⟨hC,ht,hr⟩ := C.property
    exact matrix_le_corner_sup hk C.val hC ht hr
  · apply iSup_le
    intro w
    exact le_iSup (fun C : admissible n κ=>cap (uniformSphere n) (coords n) C.val)
      ⟨_,corner_admissible hk w⟩

theorem attained_corner {n : ℕ} [NeZero n] {κ : ℝ} (hk : 1≤κ) :
    ∃ w : corners (ι:=Fin n) κ,maxCap n κ=cornerCap κ w := by
  classical
  let W := corners (ι:=Fin n) κ
  have hfin : W.Finite := Set.Finite.pi (fun _ => (Set.finite_singleton κ).insert 1)
  let _ : Fintype W := hfin.fintype
  have : Nonempty W := ⟨⟨fun _=>1,fun _ _ => Or.inl rfl⟩⟩
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ (cornerCap (n:=n) κ) Finset.univ_nonempty
  refine ⟨w,?_⟩
  rw [maxCap_eq_corner hk]
  exact le_antisymm (iSup_le (fun v => hw v (Finset.mem_univ v))) (le_iSup _ w)

theorem maxCap_one (n : ℕ) [NeZero n] : maxCap n 1=1 := by
  obtain ⟨w,hw⟩ := attained_corner (n:=n) le_rfl
  have hs : w.val=fun _=>1 := by
    funext i
    simpa using w.property i (Set.mem_univ i)
  rw [hw,cornerCap,hs]
  convert SphereCap.uniformSphere_flat_cap (n:=n) using 2
  ext i j
  by_cases h : i=j <;> simp [normalized,mass,h]

end
end MuonOutlier.Specht
