import MuonOutlier.PositiveSlope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropic comparison of the sphere's quadratic Cramér transform with the density cap. -/
namespace MuonOutlier.Cramer
open Set Real MeasureTheory Filter Moments SphereGain SphereRotation Matrix
open scoped BigOperators ENNReal
noncomputable section
variable {n:ℕ} [NeZero n]
local notation "μ" => uniformSphere n
abbrev Mat (n:ℕ) := Matrix (Fin n) (Fin n) ℝ

def quad (H : Mat n) (x : Fin n→ℝ) := dotProduct x (H.mulVec x)
def qSphere (H : Mat n) (z : Direction n) := quad H (coords n z)

omit [NeZero n] in
@[fun_prop] theorem qSphere_continuous (H : Mat n) : Continuous (qSphere H) := by
  unfold qSphere quad coords dotProduct Matrix.mulVec
  fun_prop

def sphereMGF (H : Mat n) := ∫ z,exp (qSphere H z) ∂μ

theorem sphereMGF_pos (H : Mat n) : 0<sphereMGF H := by
  have h : Integrable (fun z=>exp (qSphere H z)) μ := (qSphere_continuous H).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (fun z=>(exp_pos (qSphere H z)).le) h).mpr
  simp [Function.support,exp_ne_zero]

omit [NeZero n] in
theorem weighted_test {C : Mat n} {K : NNReal} {f : Direction n→ℝ} (H : Mat n)
    (hf : Feasible μ (coords n) C K f) :
    Integrable (fun z=>f z*qSphere H z) μ ∧ (∫ z,f z*qSphere H z ∂μ)=(H*C).trace := by
  let F := fun (i j:Fin n) z=>(f z*coord j z*coord i z)*H i j
  have he (z) : f z*qSphere H z=∑ i,∑ j,F i j z := by
    simp only [qSphere,quad,dotProduct,Matrix.mulVec,Finset.mul_sum,coords,F]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi i j : Integrable (F i j) μ := (hf.2.2.2 j i).1.mul_const _
  simp only [he]
  refine ⟨integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi i j)),?_⟩
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hi _ j)]
  change (∑ i,∑ j,∫ z,(f z*coord j z*coord i z)*H i j ∂μ)=(H*C).trace
  simp_rw [integral_mul_const,show ∀i j,(∫ z,f z*coord j z*coord i z ∂μ)=C j i from fun i j=>(hf.2.2.2 j i).2]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,mul_comm]

theorem entropy_int {C : Mat n} {K : NNReal} {f : Direction n→ℝ} (hf : Feasible μ (coords n) C K f) :
    Integrable (fun z=>f z*log (f z)) μ := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=(K:ℝ))).bddAbove_image continuous_mul_log.norm.continuousOn
  apply (integrable_const M).mono' (continuous_mul_log.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
  filter_upwards [hf.2.1] with z hz
  exact hM ⟨f z,hz,rfl⟩

theorem score_entropy {C : Mat n} {K : NNReal} {f : Direction n→ℝ} (H : Mat n)
    (hf : Feasible μ (coords n) C K f) :
    (H*C).trace-log (sphereMGF H)≤ ∫ z,f z*log (f z) ∂μ := by
  let Q:=qSphere H
  let Z:=sphereMGF H
  have hZ : 0<Z := sphereMGF_pos H
  have hq := weighted_test H hf
  have hi : Integrable (fun z=>exp (Q z)) μ :=
    (qSphere_continuous H).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr := (hi.div_const Z).sub hf.1
  have hl := ((hq.1.sub (hf.1.mul_const (log Z))).sub (entropy_int hf))
  have hh : ∀ᵐ z ∂μ,f z*Q z-f z*log Z-f z*log (f z) ≤ exp (Q z)/Z-f z := by
    filter_upwards [hf.2.1] with z hz
    rcases hz.1.eq_or_lt with h0|h0
    · rw [←h0]; simp [div_nonneg (exp_pos _).le hZ.le]
    · have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (div_pos (exp_pos (Q z)) hZ) h0)) h0.le
      rw [log_div (div_pos (exp_pos _) hZ).ne' h0.ne',log_div (exp_pos _).ne' hZ.ne',log_exp,
        sub_mul (exp (Q z)/Z/f z) 1 (f z),div_mul_cancel₀ _ h0.ne',one_mul] at h
      linarith
  have Hle := integral_mono_ae hl hr hh
  change (∫ z,f z*qSphere H z-f z*log Z-f z*log (f z) ∂μ)≤∫ z,exp (Q z)/Z-f z ∂μ at Hle
  have hp : Integrable (fun z=>f z*qSphere H z-f z*log Z) μ := hq.1.sub (hf.1.mul_const _)
  rw [integral_sub hp (entropy_int hf),integral_sub hq.1 (hf.1.mul_const (log Z)),integral_mul_const,
    integral_sub (hi.div_const _) hf.1,integral_div,hf.2.2.1,one_mul] at Hle
  change (∫ z,f z*qSphere H z ∂μ)-log Z-(∫ z,f z*log (f z) ∂μ)≤Z/Z-1 at Hle
  rw [hq.2,div_self hZ.ne'] at Hle
  linarith

theorem entropy_le_log_cap {C : Mat n} {K : NNReal} {f : Direction n→ℝ}
    (hf : Feasible μ (coords n) C K f) : (∫ z,f z*log (f z) ∂μ)≤log K := by
  have h : ∀ᵐ z ∂μ,f z*log (f z)≤f z*log K := by
    filter_upwards [hf.2.1] with z hz
    rcases hz.1.eq_or_lt with h0|h0
    · simp [←h0]
    · exact mul_le_mul_of_nonneg_left (log_le_log h0 hz.2) h0.le
  have hl := integral_mono_ae (entropy_int hf) (hf.1.mul_const (log K)) h
  simpa only [integral_mul_const,hf.2.2.1,one_mul] using hl

def sphereRate (C : Mat n) : EReal := ⨆ H : {H : Mat n // H.IsHermitian},
  (((H.val*C).trace-log (sphereMGF H.val):ℝ):EReal)

theorem score_le_cost (C H : Mat n) :
    ENNReal.ofReal (exp ((H*C).trace-log (sphereMGF H)))≤cap μ (coords n) C := by
  apply le_sInf
  rintro _ ⟨K,f,rfl,hf⟩
  have hl := (score_entropy H hf).trans (entropy_le_log_cap hf)
  have hh := integral_mono_ae hf.1 (integrable_const (K:ℝ)) (hf.2.1.mono fun _ h=>h.2)
  have hK : (1:ℝ)≤K := by simpa only [hf.2.2.1,integral_const,probReal_univ,one_smul] using hh
  have he := exp_le_exp.mpr hl
  rw [exp_log (zero_lt_one.trans_le hK)] at he
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal he

end
end MuonOutlier.Cramer
