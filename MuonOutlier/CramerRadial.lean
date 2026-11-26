import MuonOutlier.CramerGaussianRate
import MuonOutlier.ModerateRadial

/-! Conditional radial Jensen inequality for the actual quadratic MGFs. -/
namespace MuonOutlier.Cramer
open Real Set MeasureTheory ProbabilityTheory Filter Matrix MatchedMatrix MatrixBlockObjective GaussianDirection SphereGain
open scoped ENNReal
noncomputable section

theorem radial_square (m:ℕ) : (∫ r,r^2 ∂gaussianRadialLaw (m+1))=1 := by
  rw [gaussianRadialLaw_eq,integral_map (show Measurable (@RadialMoments.gaussianRadius (m+1)) by
    unfold RadialMoments.gaussianRadius; fun_prop).aemeasurable (by fun_prop)]
  exact RadialMoments.gaussian_second _ (Nat.succ_pos _)

theorem radial_jensen (m:ℕ) (y:ℝ) :
    ENNReal.ofReal (exp y)≤∫⁻ r,ENNReal.ofReal (exp (y*r^2)) ∂gaussianRadialLaw (m+1) := by
  let ρ:=gaussianRadialLaw (m+1)
  have hrm : Measurable (@normalRadius (m+1)) := by unfold normalRadius; fun_prop
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).mpr inferInstance
  have hr := radial_square m
  have hi : Integrable (fun r:ℝ=>r^2) ρ := by
    by_contra h
    have := integral_undef h
    change (∫ r,r^2 ∂ρ)=1 at hr
    linarith
  by_cases hI : Integrable (fun r:ℝ=>exp (y*r^2)) ρ
  · rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun r=>(exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have ht (r:ℝ) : exp y*((1-y)+y*r^2)≤exp (y*r^2) := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y*r^2-y)) (exp_pos y).le
      rw [←exp_add,add_sub_cancel] at h
      linarith
    have hj := integral_mono (((integrable_const (1-y)).add (hi.const_mul y)).const_mul (exp y)) hI ht
    change (∫ r,exp y*((1-y)+y*r^2) ∂ρ)≤_ at hj
    rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,hr,
      integral_const,probReal_univ,one_smul] at hj
    simpa using hj
  · have hn := (lintegral_ofReal_ne_top_iff_integrable (show AEStronglyMeasurable (fun r:ℝ=>exp (y*r^2)) ρ by fun_prop)
      (ae_of_all _ fun r=>(exp_pos _).le)).not.mpr hI
    exact (not_ne_iff.mp hn) ▸ le_top

theorem quad_rescale {n:ℕ} (H : Mat n) (x : EuclideanSpace ℝ (Fin n)) (r:ℝ) :
    quad H (r • x).ofLp=r^2*quad H x.ofLp := by
  unfold quad
  rw [show (r • x).ofLp=r • x.ofLp from rfl,mulVec_smul,dotProduct_smul,smul_dotProduct]
  simp [smul_eq_mul,pow_two,mul_assoc]

theorem sphere_le_gaussian_mgf {m:ℕ} (H : Mat (m+1)) :
    ENNReal.ofReal (sphereMGF (((m+1:ℕ):ℝ) • H))≤gaussianMGF H := by
  let N:=((m+1:ℕ):ℝ)
  let cost:=fun (x:Space m)=>ENNReal.ofReal (exp (N*quad H x.ofLp))
  let ρ:=gaussianRadialLaw (m+1)
  let σ:=ambientSphere (m+1)
  have hrm : Measurable (@normalRadius (m+1)) := by unfold normalRadius; fun_prop
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).mpr inferInstance
  have hN : 0<N := by unfold N; positivity
  have hcost : Measurable cost := by unfold cost quad dotProduct Matrix.mulVec; fun_prop
  have he (x : Space m) : cost ((sqrt N)⁻¹ • x)=ENNReal.ofReal (exp (quad H x.ofLp)) := by
    unfold cost
    rw [quad_rescale,inv_pow,sq_sqrt hN.le,←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
  have hs (x : Direction (m+1)) : exp (qSphere (N • H) x)=exp (N*quad H x.val.ofLp) := by
    change exp (dotProduct x.val.ofLp ((N • H).mulVec x.val.ofLp))=exp (N*dotProduct x.val.ofLp (H.mulVec x.val.ofLp))
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hi : Integrable (fun z=>exp (qSphere (N • H) z)) (uniformSphere (m+1)) :=
    (qSphere_continuous _).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [sphereMGF,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x=>(exp_pos _).le)]
  have hmain : (∫⁻ x,cost x ∂σ) ≤ ∫⁻ p : ℝ × Space m,cost (p.1 • p.2) ∂ρ.prod σ := by
    rw [lintegral_prod_symm (fun p:ℝ × Space m=>cost (p.1 • p.2)) ((hcost.comp (show Measurable (fun p : ℝ × Space m=>p.1 • p.2) by fun_prop)).aemeasurable)]
    apply lintegral_mono
    intro x
    apply (radial_jensen m (N*quad H x.ofLp)).trans_eq
    apply lintegral_congr
    intro r
    simp only [cost,quad_rescale]
    congr 2
    ring
  have hleft : (∫⁻ x,cost x ∂σ) = ∫⁻ z,ENNReal.ofReal (exp (qSphere (N • H) z)) ∂uniformSphere (m+1) := by
    rw [show σ=(uniformSphere (m+1)).map (fun z=>z.val) from rfl,lintegral_map hcost measurable_subtype_coe]
    apply lintegral_congr
    exact fun z=>congrArg ENNReal.ofReal (hs z).symm
  rw [←hleft]
  apply hmain.trans_eq
  have h := congrArg (fun ν : Measure (Space m)=>∫⁻ x,cost x ∂ν) (independent_product_reconstruction m)
  change (∫⁻ x,cost x ∂Measure.map _ (ρ.prod σ))=∫⁻ x,cost x ∂Measure.map _ _ at h
  rw [lintegral_map hcost (by fun_prop),lintegral_map hcost (by fun_prop)] at h
  apply h.trans
  apply lintegral_congr
  exact fun x=>he x

end
end MuonOutlier.Cramer
