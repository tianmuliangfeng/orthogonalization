import MuonOutlier.Moments
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Analysis.Convex.Basic

/-! Convexity of the density cap itself on full matrices. An empty
feasible set is retained as an infinite value. -/
namespace MuonOutlier.Moments
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω]

theorem weighted_feasible {μ : Measure Ω} {v : Ω→ι→ℝ} {C D : Matrix ι ι ℝ} {f g : Ω→ℝ}
    {K L a b : ℝ≥0} (hab : a+b=1) (hf : Feasible μ v C K f) (hg : Feasible μ v D L g) :
    Feasible μ v ((a:ℝ) • C+(b:ℝ) • D) (a*K+b*L) (fun z=>(a:ℝ)*f z+(b:ℝ)*g z) := by
  obtain ⟨fi,fb,fn,fm⟩ := hf
  obtain ⟨gi,gb,gn,gm⟩ := hg
  refine ⟨(fi.const_mul _).add (gi.const_mul _),?_,?_,?_⟩
  · filter_upwards [fb,gb] with z hz hz'
    exact ⟨add_nonneg (mul_nonneg a.property hz.1) (mul_nonneg b.property hz'.1),
      add_le_add (mul_le_mul_of_nonneg_left hz.2 a.property) (mul_le_mul_of_nonneg_left hz'.2 b.property)⟩
  · rw [integral_add (fi.const_mul _) (gi.const_mul _),integral_const_mul,integral_const_mul,fn,gn,mul_one,mul_one]
    exact_mod_cast hab
  · intro i j
    have eq (z : Ω) : ((a:ℝ)*f z+(b:ℝ)*g z)*v z i*v z j=
        (a:ℝ)*(f z*v z i*v z j)+(b:ℝ)*(g z*v z i*v z j) := by ring
    simp only [eq]
    have h1 := (fm i j).1.const_mul (a:ℝ)
    have h2 := (gm i j).1.const_mul (b:ℝ)
    refine ⟨h1.add h2,?_⟩
    rw [integral_add h1 h2,integral_const_mul,integral_const_mul,(fm i j).2,(gm i j).2]
    rfl

theorem convex_cap (μ : Measure Ω) (v : Ω→ι→ℝ) (C D : Matrix ι ι ℝ)
    (a b : ℝ≥0) (hab : a+b=1) :
    cap μ v ((a:ℝ) • C+(b:ℝ) • D) ≤ (a:ℝ≥0∞)*cap μ v C+(b:ℝ≥0∞)*cap μ v D := by
  by_cases ha : a=0
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  by_cases hb : b=0
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have ha' : (a:ℝ≥0∞)≠0 := by exact_mod_cast ha
  have hb' : (b:ℝ≥0∞)≠0 := by exact_mod_cast hb
  change _≤(a:ℝ≥0∞)*sInf _+(b:ℝ≥0∞)*sInf _
  rw [sInf_eq_iInf',sInf_eq_iInf',ENNReal.mul_iInf_of_ne ha' ENNReal.coe_ne_top,
    ENNReal.mul_iInf_of_ne hb' ENNReal.coe_ne_top,ENNReal.iInf_add]
  apply le_iInf
  rintro ⟨_,K,f,rfl,hf⟩
  rw [ENNReal.add_iInf]
  apply le_iInf
  rintro ⟨_,L,g,rfl,hg⟩
  change _ ≤ (a:ℝ≥0∞)*K+(b:ℝ≥0∞)*L
  rw [← ENNReal.coe_mul,← ENNReal.coe_mul,← ENNReal.coe_add]
  exact sInf_le ⟨a*K+b*L,_,rfl,weighted_feasible hab hf hg⟩

end
end MuonOutlier.Moments
