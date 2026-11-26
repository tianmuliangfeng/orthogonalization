import MuonOutlier.SpechtGeometry
import MuonOutlier.SphereRotation

/-! Convex mixture of feasible spherical densities and the worst spectral vertices. -/
namespace MuonOutlier.Specht
open Set MeasureTheory Moments SphereGain SphereRotation
open scoped BigOperators ENNReal NNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]

theorem feasible_mix {μ : Measure Ω} {v : Ω→ι→ℝ} {x y : ι→ℝ} {K L : ℝ≥0} {f g : Ω→ℝ}
    (hf : Feasible μ v (Matrix.diagonal x) K f) (hg : Feasible μ v (Matrix.diagonal y) L g)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) :
    Feasible μ v (Matrix.diagonal (a • x+b • y)) (max K L) (fun u=> a*f u+b*g u) := by
  obtain ⟨fi,fb,fn,fm⟩ := hf
  obtain ⟨gi,gb,gn,gm⟩ := hg
  refine ⟨(fi.const_mul a).add (gi.const_mul b),?_,?_,?_⟩
  · filter_upwards [fb,gb] with u hf hg
    refine ⟨add_nonneg (mul_nonneg ha hf.1) (mul_nonneg hb hg.1),?_⟩
    have hK : (K:ℝ)≤((max K L:ℝ≥0):ℝ) := by exact_mod_cast le_max_left K L
    have hL : (L:ℝ)≤((max K L:ℝ≥0):ℝ) := by exact_mod_cast le_max_right K L
    calc
      _ ≤ a*↑(max K L)+b*↑(max K L) := add_le_add (mul_le_mul_of_nonneg_left (hf.2.trans hK) ha)
        (mul_le_mul_of_nonneg_left (hg.2.trans hL) hb)
      _ = _ := by rw [←add_mul,hs,one_mul]
  · rw [integral_add (fi.const_mul _) (gi.const_mul _),integral_const_mul,integral_const_mul,fn,gn,
      mul_one,mul_one,hs]
  · intro i j
    have he (u:Ω) : (a*f u+b*g u)*v u i*v u j=a*(f u*v u i*v u j)+b*(g u*v u i*v u j) := by ring
    simp only [he]
    have hi := (fm i j).1.const_mul a
    have hj := (gm i j).1.const_mul b
    refine ⟨hi.add hj,?_⟩
    rw [integral_add hi hj,integral_const_mul,integral_const_mul,(fm i j).2,(gm i j).2]
    by_cases h : i=j <;> simp [h]

theorem convex_cap_lt (μ : Measure Ω) (v : Ω→ι→ℝ) (T : ℝ≥0∞) :
    Convex ℝ {x : ι→ℝ | cap μ v (Matrix.diagonal x)<T} := by
  intro x hx y hy a b ha hb hs
  change cap μ v (Matrix.diagonal x)<T at hx
  change cap μ v (Matrix.diagonal y)<T at hy
  unfold cap at hx hy
  obtain ⟨_,⟨K,f,rfl,hf⟩,hlt⟩ := sInf_lt_iff.mp hx
  obtain ⟨_,⟨L,g,rfl,hg⟩,hlt'⟩ := sInf_lt_iff.mp hy
  change cap μ v (Matrix.diagonal (a • x+b • y))<T
  calc
    _ ≤ (↑(max K L):ℝ≥0∞) := by
      unfold cap
      apply sInf_le
      exact ⟨max K L, _,rfl,feasible_mix hf hg ha hb hs⟩
    _ < T := by exact_mod_cast max_lt hlt hlt'

/-- At every width and for every admissible matrix, one of the normalized
box corner spectra has a cost at least as large, including the flat corner. -/
theorem matrix_le_corner_sup {n : ℕ} [NeZero n] {κ : ℝ} (hk : 1≤κ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (htr : C.trace=1)
    (hr : ∀ i j,hC.isHermitian.eigenvalues i≤κ*hC.isHermitian.eigenvalues j) :
    cap (uniformSphere n) (coords n) C ≤
      ⨆ w : corners (ι:=Fin n) κ,
        cap (uniformSphere n) (coords n) (Matrix.diagonal (normalized w.val)) := by
  rw [←cap_eigenbasis_eq C hC.isHermitian]
  apply le_of_forall_gt_imp_ge_of_dense
  intro T hT
  apply le_of_lt
  apply convexHull_min (t:={x | cap (uniformSphere n) (coords n) (Matrix.diagonal x)<T}) ?_
    (convex_cap_lt _ _ T) (spectrum_mem hk _ hC.eigenvalues_pos
      (hC.isHermitian.trace_eq_sum_eigenvalues ▸ htr) hr)
  rintro _ ⟨w,hw,rfl⟩
  exact (le_iSup (fun v : corners (ι:=Fin n) κ =>
    cap (uniformSphere n) (coords n) (Matrix.diagonal (normalized v.val))) ⟨w,hw⟩).trans_lt hT

end
end MuonOutlier.Specht
