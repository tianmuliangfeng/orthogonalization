import MuonOutlier.SpechtGeometry
import Mathlib.Analysis.Convex.Extreme

/-! The trace hyperplane section of the cone of condition-bounded spectra. -/
namespace MuonOutlier.Specht
open Set
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

def spectralPolytope (κ : ℝ) : Set (ι→ℝ) :=
  {x | mass x=1 ∧ ∀ i j,x i≤κ*x j}

def mixedCorners (κ : ℝ) : Set (ι→ℝ) :=
  {w | w∈corners κ ∧ (∃ i,w i=1) ∧ ∃ j,w j=κ}

theorem polytope_convex (κ : ℝ) : Convex ℝ (spectralPolytope (ι:=ι) κ) := by
  intro x hx y hy a b ha hb hab
  constructor
  · simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum]
    change a*mass x+b*mass y=1
    rw [hx.1,hy.1,mul_one,mul_one,hab]
  · intro i j
    change a*x i+b*y i≤κ*(a*x j+b*y j)
    calc
      _ ≤ a*(κ*x j)+b*(κ*y j) := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i j) ha) (mul_le_mul_of_nonneg_left (hy.2 i j) hb)
      _ = _ := by ring

theorem corner_mass_pos [Nonempty ι] {κ : ℝ} (hk:1≤κ) {w : ι→ℝ} (hw:w∈corners κ) : 0<mass w := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  rcases (show w i=1 ∨ w i=κ from hw i (mem_univ i)) with hi|hi
  · rw [hi]; exact zero_lt_one
  · rw [hi]; exact zero_lt_one.trans_le hk

theorem corner_mem_polytope [Nonempty ι] {κ:ℝ} (hk:1≤κ) {w:ι→ℝ} (hw:w∈corners κ) :
    normalized w∈spectralPolytope κ := by
  have hp:=corner_mass_pos hk hw
  constructor
  · simpa only [mass,normalized,←Finset.sum_div] using div_self hp.ne'
  · intro i j
    change w i/mass w ≤ κ*(w j/mass w)
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    rcases (show w i=1 ∨ w i=κ from hw i (mem_univ i)) with hi|hi <;>
      rcases (show w j=1 ∨ w j=κ from hw j (mem_univ j)) with hj|hj <;>
      rw [hi,hj] <;> nlinarith [mul_nonneg (sub_nonneg.mpr hk) (zero_le_one.trans hk)]

theorem normalize_constant [Nonempty ι] {c:ℝ} (hc : c≠0) :
    normalized (fun _:ι=>c)=fun _=>(Fintype.card ι:ℝ)⁻¹ := by
  funext i
  simp only [normalized,mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [hc,(Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ)<Fintype.card ι).ne']

theorem flat_in_mixed_hull [Nontrivial ι] {κ:ℝ} (hk:1<κ) :
    (fun _:ι=>(Fintype.card ι:ℝ)⁻¹)∈convexHull ℝ (normalized '' mixedCorners κ) := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let w : ι→ℝ := fun t=>if t=i then κ else 1
  let v : ι→ℝ := fun t=>if t=i then 1 else κ
  have hw : w∈mixedCorners κ := ⟨fun t _=>by by_cases h:t=i <;> simp [w,h],⟨j,by simp [w,hij.symm]⟩,⟨i,by simp [w]⟩⟩
  have hv : v∈mixedCorners κ := ⟨fun t _=>by by_cases h:t=i <;> simp [v,h],⟨i,by simp [v]⟩,⟨j,by simp [v,hij.symm]⟩⟩
  let S:=convexHull ℝ (normalized '' mixedCorners (ι:=ι) κ)
  have H := convex_positive_cone (convex_convexHull ℝ (normalized '' mixedCorners (ι:=ι) κ))
    (show 0<mass w ∧ normalized w∈S from ⟨corner_mass_pos hk.le hw.1,subset_convexHull ℝ _ ⟨w,hw,rfl⟩⟩)
    (show 0<mass v ∧ normalized v∈S from ⟨corner_mass_pos hk.le hv.1,subset_convexHull ℝ _ ⟨v,hv,rfl⟩⟩)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have hmix : (1/2:ℝ) • w+(1/2:ℝ) • v=fun _=>(κ+1)/2 := by
    funext t
    by_cases h:t=i <;> simp [w,v,h] <;> ring
  have hh := (hmix ▸ H).2
  rwa [normalize_constant (ι:=ι) (by linarith : (κ+1)/2≠0)] at hh

theorem polytope_eq_mixed_hull [Nontrivial ι] {κ:ℝ} (hk:1<κ) :
    spectralPolytope (ι:=ι) κ=convexHull ℝ (normalized '' mixedCorners κ) := by
  apply subset_antisymm
  · intro x hx
    have hxp : ∃ j,0<x j := by
      by_contra! hn
      have h := Finset.sum_nonpos (s:=Finset.univ) (fun i _=>hn i)
      change mass x≤0 at h
      linarith [hx.1]
    obtain ⟨j,hj⟩ := hxp
    have hp (i:ι) : 0<x i := pos_of_mul_pos_right (hj.trans_le (hx.2 j i)) (zero_le_one.trans hk.le)
    apply (convexHull_min (t:=convexHull ℝ (normalized '' mixedCorners κ)) ?_ (convex_convexHull ℝ _))
        (spectrum_mem hk.le x hp hx.1 hx.2)
    rintro _ ⟨w,hw,rfl⟩
    by_cases h1 : ∃ i,w i=1
    · by_cases hκ : ∃ i,w i=κ
      · exact subset_convexHull ℝ _ ⟨w,⟨hw,h1,hκ⟩,rfl⟩
      · have hc : w=fun _=>1 := funext fun i=>(show w i=1 ∨ w i=κ from hw i (mem_univ i)).resolve_right (fun hi=>hκ ⟨i,hi⟩)
        rw [hc,normalize_constant one_ne_zero]; exact flat_in_mixed_hull hk
    · have hc : w=fun _=>κ := funext fun i=>(show w i=1 ∨ w i=κ from hw i (mem_univ i)).resolve_left (fun hi=>h1 ⟨i,hi⟩)
      rw [hc,normalize_constant (zero_lt_one.trans hk).ne']; exact flat_in_mixed_hull hk
  · apply convexHull_min _ (polytope_convex κ)
    rintro _ ⟨w,hw,rfl⟩
    exact corner_mem_polytope hk.le hw.1

end
end MuonOutlier.Specht
