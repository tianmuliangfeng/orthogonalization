import MuonOutlier.SpechtPolytope

/-! Exact extreme points of the condition-number polytope in Appendix B. -/
namespace MuonOutlier.Specht
open Set
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem mixed_corner_extreme [Nonempty ι] {κ:ℝ} (hk:1<κ) {w:ι→ℝ} (hw:w∈mixedCorners κ) :
    normalized w∈(spectralPolytope κ).extremePoints ℝ := by
  obtain ⟨hbox,⟨l,hl⟩,⟨h,hh⟩⟩ := hw
  refine ⟨corner_mem_polytope hk.le hbox,?_⟩
  rintro y hy z hz ⟨a,b,ha,hb,_,hab⟩
  have heq (i:ι) : a*y i+b*z i=w i/mass w := congrFun hab i
  have htight (i j:ι) (hi:w i=κ) (hj:w j=1) : y i=κ*y j := by
    have he : a*(κ*y j-y i)+b*(κ*z j-z i)=0 := by
      calc
        _ = κ*(a*y j+b*z j)-(a*y i+b*z i) := by ring
        _ = 0 := by rw [heq,heq,hi,hj]; ring
    have ho := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr (hy.2 i j)))
      (mul_nonneg hb.le (sub_nonneg.mpr (hz.2 i j)))).mp he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ho.1).resolve_left ha.ne')).symm
  have hval (i:ι) : y i=w i*y l := by
    rcases (show w i=1 ∨ w i=κ from hbox i (mem_univ i)) with hi|hi
    · rw [hi,one_mul]
      apply mul_left_cancel₀ (zero_lt_one.trans hk).ne'
      exact (htight h i hh hi).symm.trans (htight h l hh hl)
    · rw [hi]; exact htight i l hi hl
  have hm : mass w*y l=1 := by
    calc
      _ = ∑ i,w i*y l := Finset.sum_mul ..
      _ = mass y := Finset.sum_congr rfl (fun i _=>(hval i).symm)
      _ = 1 := hy.1
  funext i
  rw [hval,normalized]
  exact (eq_div_iff (corner_mass_pos hk.le hbox).ne').mpr (by
    calc
      _ = w i*(mass w*y l) := by ring
      _ = w i := by rw [hm,mul_one])

/-- At dimension at least two the extreme spectra have exactly two distinct levels,
with ratio κ. Both levels occur. -/
theorem extreme_points [Nontrivial ι] {κ:ℝ} (hk:1<κ) :
    (spectralPolytope (ι:=ι) κ).extremePoints ℝ=normalized '' mixedCorners κ := by
  apply subset_antisymm
  · rw [polytope_eq_mixed_hull hk]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨w,hw,rfl⟩
    exact mixed_corner_extreme hk hw

/-- At dimension one the trace hyperplane consists of the flat spectrum. -/
theorem extreme_points_one {κ:ℝ} (hk:1≤κ) :
    (spectralPolytope (ι:=Fin 1) κ).extremePoints ℝ={fun _=>1} := by
  have he : spectralPolytope (ι:=Fin 1) κ={fun _=>1} := by
    ext w
    constructor
    · intro hw
      apply Set.mem_singleton_iff.mpr
      funext i
      fin_cases i
      simpa [mass] using hw.1
    · rintro rfl
      refine ⟨by simp [mass],fun _ _=>?_⟩
      simpa only [mul_one] using hk
  rw [he,extremePoints_singleton]

end
end MuonOutlier.Specht
