import MuonOutlier.StationaryValue
import MuonOutlier.BlockStationarity

namespace MuonOutlier.FiniteStationarity
open MeasureTheory Real Filter Set WithLp
open scoped BigOperators Topology
noncomputable section
variable {J Ω E : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def vary (x : J → ℝ) (j : J) (t : ℝ) : J → ℝ := fun i => x i + if i=j then t else 0

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω] in
theorem response_vary (W : Ω → J → E) (x : J → ℝ) (j : J) (t : ℝ) (z : Ω) :
    response W (vary x j t) z = response W x z + t • W z j := by
  simp [response,vary,add_smul,ite_smul,Finset.sum_add_distrib]

theorem equations_iff_optimal (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → J → E)
    (hw : ∀ j, Measurable (fun z => W z j)) (hi : ∀ j, Integrable (fun z => W z j) μ)
    (s x : J → ℝ) {B : ℝ} (hB : 0≤B) (hk : ∀ᵐ z ∂μ, ‖response W x z‖ ≠ 1) :
    IsLocalMax (gain μ W s B) x ↔
      ∀ j, s j = B*∫ z, slope (response W x z) (W z j) ∂μ := by
  constructor
  · intro hm j
    have hA : Measurable (response W x) :=
      Finset.measurable_sum _ (fun k _ => measurable_const.smul (hw k))
    have hiA : Integrable (response W x) μ :=
      integrable_finsetSum _ (fun k _ => (hi k).smul (x k))
    have hh := (expected_derivative μ (response W x) (fun z => W z j) hA (hw j) hiA.norm (hi j).norm hk).2
    let l := ∑ k, s k*x k
    have hd : HasDerivAt (fun t : ℝ => l + s j*t - B*∫ z, hingeLine (response W x z) (W z j) t ∂μ)
      (s j-B*∫ z, slope (response W x z) (W z j) ∂μ) 0 := by
      simpa [Pi.sub_def] using (((hasDerivAt_id (0:ℝ)).const_mul (s j)).const_add l).sub (hh.const_mul B)
    have hf : Continuous (vary x j) := continuous_pi fun i => by
      by_cases e : i=j <;> simp [vary,e] <;> fun_prop
    have h0 : vary x j 0 = x := by ext i; simp [vary]
    have hlocal := (show IsLocalMax (gain μ W s B) (vary x j 0) by rwa [h0]).comp_continuous hf.continuousAt
    have he : (gain μ W s B) ∘ vary x j = (fun t : ℝ => l + s j*t - B*∫ z, hingeLine (response W x z) (W z j) t ∂μ) := by
      funext t
      simp [gain,response_vary,hingeLine,vary,l,mul_add,mul_ite,Finset.sum_add_distrib]
    rw [he] at hlocal
    exact sub_eq_zero.mp (hd.deriv.symm.trans hlocal.deriv_eq_zero)
  · intro hh
    exact Eventually.of_forall (global_of_stationary μ W hw hi x s hB hh).1

omit [MeasurableSpace Ω] in
theorem response_weighted (U : Ω → J → ℝ) (R : Ω → ℝ) (x : J → ℝ) (z : Ω) :
    response (fun z j => R z • weightBasis (U z) j) x z = R z • weighted (U z) x := by
  ext i
  change EuclideanSpace.projₗ i (∑ j, x j • R z • weightBasis (U z) j) = _
  simp [map_sum,weightBasis,weighted,PiLp.single_apply,mul_comm,mul_left_comm]

end
end MuonOutlier.FiniteStationarity
