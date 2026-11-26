import MuonOutlier.Moments
import Mathlib.Basic.ENNReal.Inv

/-! Zonoid trimming of a random outer product on its probability space.
At trimming level p each barycentric density has mean one and is bounded by 1/p. -/
namespace MuonOutlier.Moments
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω]

def trimmedRegion (μ : Measure Ω) (v : Ω→ι→ℝ) (p : ℝ≥0) : Set (Matrix ι ι ℝ) :=
  {C | ∃ f : Ω→ℝ, Feasible μ v C p⁻¹ f}

def zonoidDepth (μ : Measure Ω) (v : Ω→ι→ℝ) (C : Matrix ι ι ℝ) : ℝ≥0∞ :=
  sSup {a | ∃ p : ℝ≥0, a=(p:ℝ≥0∞) ∧ 0<p ∧ p≤1 ∧ C∈trimmedRegion μ v p}

theorem zonoid_eq_inv_cap (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω→ι→ℝ) (C : Matrix ι ι ℝ) :
    zonoidDepth μ v C=(cap μ v C)⁻¹ := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨p,rfl,hp,_,f,hf⟩
    have hb : cap μ v C ≤ ((p⁻¹:ℝ≥0):ℝ≥0∞) := sInf_le ⟨p⁻¹,f,rfl,hf⟩
    rw [ENNReal.coe_inv hp.ne'] at hb
    simpa only [inv_inv] using ENNReal.inv_le_inv' hb
  · rw [cap,ENNReal.inv_sInf]
    apply iSup_le
    intro a
    apply iSup_le
    rintro ⟨k,f,rfl,hf⟩
    have hreal : (1:ℝ)≤k := by
      have h := integral_mono_ae hf.1 (integrable_const (k:ℝ)) (hf.2.1.mono fun _ hz=>hz.2)
      simpa only [hf.2.2.1,integral_const,probReal_univ,one_smul] using h
    have hk : (1:ℝ≥0)≤k := by exact_mod_cast hreal
    have hk0 : 0<k := zero_lt_one.trans_le hk
    apply le_sSup
    refine ⟨k⁻¹,(ENNReal.coe_inv hk0.ne').symm,inv_pos.mpr hk0,?_,f,?_⟩
    · simpa only [one_div,inv_one] using (one_div_le_one_div_of_le zero_lt_one hk)
    · simpa only [inv_inv] using hf

end
end MuonOutlier.Moments
