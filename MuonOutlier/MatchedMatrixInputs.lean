import MuonOutlier.MatchedMatrixDistribution
import MuonOutlier.ShellMatrix
import MuonOutlier.GammaSums

/-! Concrete marginal laws and independent radius–angle inputs of H.1. -/
namespace MuonOutlier.MatchedMatrix
open MeasureTheory ProbabilityTheory Set Filter SphereGain MatrixBlockObjective SpectralSequence
  SpectralMatrixLimit ShellMatrix RadialMoments GaussianDirection GammaSums
open scoped Topology BigOperators ENNReal
noncomputable section

def lowerRadius (n : ℕ) := meanRadius n - halfWidth (meanRadius n)
def upperRadius (n : ℕ) := meanRadius n + halfWidth (meanRadius n)
def matchedCoupling (n : ℕ) : Measure (Pair n) := (uniformRadialLaw n).prod (uniformSphere n)
def gaussianCoupling (n : ℕ) : Measure (Pair n) := (gaussianRadialLaw n).prod (uniformSphere n)

theorem width_pos {n : ℕ} (hn : 0 < n) : 0 < halfWidth (meanRadius n) := by
  have h := (gaussian_variance n hn).2
  unfold halfWidth meanRadius
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr h))

theorem actual_shell_bounds {n : ℕ} (hn : 0<n) :
    IsProbabilityMeasure (matchedCoupling n) ∧ (matchedCoupling n).map Prod.snd = uniformSphere n ∧
    lowerRadius n ≤ upperRadius n ∧
      ∀ᵐ w ∂matchedCoupling n, lowerRadius n ≤ w.1 ∧ w.1 ≤ upperRadius n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hu : IsProbabilityMeasure (uniformRadialLaw n) := uniformShell_probability _ (width_pos hn)
  have hν : IsProbabilityMeasure (matchedCoupling n) := by unfold matchedCoupling; infer_instance
  refine ⟨hν,(measurePreserving_snd (μ := uniformRadialLaw n) (ν := uniformSphere n)).map_eq,?_,?_⟩
  · unfold lowerRadius upperRadius
    linarith [width_pos hn]
  · exact (measurePreserving_fst (μ := uniformRadialLaw n) (ν := uniformSphere n)).quasiMeasurePreserving.ae
      (uniformShell_support (meanRadius n) (halfWidth (meanRadius n)))

theorem endpoint_limits : Tendsto lowerRadius atTop (𝓝 1) ∧ Tendsto upperRadius atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, 0 < lowerRadius n := gaussian_shell_endpoints

theorem matched_covariance {n : ℕ} (hn : 0<n) (i j : Fin n) :
    let f (k : Fin n) (p : Pair n) := p.1*coord k p.2
    covariance (f i) (f j) (matchedCoupling n) = (if i=j then (n:ℝ)⁻¹ else 0) ∧
    covariance (f i) (f j) (gaussianCoupling n) = (if i=j then (n:ℝ)⁻¹ else 0) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hu : IsProbabilityMeasure (uniformRadialLaw n) := uniformShell_probability _ (width_pos hn)
  have hg : IsProbabilityMeasure (gaussianRadialLaw n) :=
    (Measure.isProbabilityMeasure_map_iff (show Measurable (@normalRadius n) by unfold normalRadius; fun_prop).aemeasurable).mpr inferInstance
  exact ⟨product_input_cov _ ((equal_radial_moments hn).2.1.trans (radial_second n hn)) i j,
    product_input_cov _ (radial_second n hn) i j⟩

theorem both_radii_atomless (m : ℕ) (r : ℝ) :
    uniformRadialLaw (m+1) {r}=0 ∧ gaussianRadialLaw (m+1) {r}=0 :=
  ⟨uniformShell_singleton _ _ _,gaussian_radius_atomless m r⟩

/-- The pushforward of the product of the actual radial law and the unit
sphere law is the normalized Gaussian used for the matrix gain. -/
theorem gaussian_coupling_law (m : ℕ) :
    shellLaw (gaussianCoupling (m+1)) =
      (stdGaussian (Space m)).map (fun g => (Real.sqrt (m+1 : ℕ))⁻¹ • g) := by
  rw [← independent_product_reconstruction m]
  let ρ := gaussianRadialLaw (m+1)
  let σ := uniformSphere (m+1)
  have hρ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (show Measurable (@normalRadius (m+1)) by unfold normalRadius; fun_prop).aemeasurable).mpr inferInstance
  have hprod : (ρ.prod σ).map (fun w : Pair (m+1) => (w.1,w.2.val)) =
      ρ.prod (ambientSphere (m+1)) := by
    change (ρ.prod σ).map (Prod.map id Subtype.val) = _
    rw [← Measure.map_prod_map ρ σ measurable_id measurable_subtype_coe,Measure.map_id]
    rfl
  rw [← hprod,Measure.map_map (by fun_prop)
    (show Measurable (fun w : Pair (m+1) => (w.1,w.2.val)) by fun_prop)]
  rfl

/-- Both laws of H.1 are atomless as input vector laws, including the
one-dimensional case. -/
theorem shellLaw_atomless {n : ℕ} [NeZero n] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ r : ℝ, ρ {r}=0) (v : Input (Fin n)) :
    shellLaw (ρ.prod (uniformSphere n)) {v}=0 := by
  have hS : ρ {r | |r|=‖v‖} = 0 := by
    apply measure_mono_null (t := ({‖v‖} ∪ {-‖v‖} : Set ℝ))
    · intro r hr
      change |r|=‖v‖ at hr
      by_cases h : 0 ≤ r
      · exact Or.inl ((abs_of_nonneg h).symm.trans hr)
      · right
        change r= -‖v‖
        rw [abs_of_neg (lt_of_not_ge h)] at hr
        linarith
    · exact measure_union_null (hρ _) (hρ _)
  unfold shellLaw inputLaw
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  apply measure_mono_null (t := Prod.fst ⁻¹' {r | |r|=‖v‖})
  · intro x hx
    change x.1 • x.2.val = v at hx
    change |x.1|=‖v‖
    simpa [norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp x.2.property] using congrArg norm hx
  · have hp := measurePreserving_fst (μ := ρ) (ν := uniformSphere n)
    rw [← Measure.map_apply measurable_fst (measurableSet_eq_fun (by fun_prop) measurable_const),hp.map_eq,hS]


theorem gaussian_coupling_loss {J F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m : ℕ) (B : ℝ) (L : Layout J (m+1)) (P Q : Fin (m+1) → F) :
    rectLoss (shellLaw (gaussianCoupling (m+1))) 1 B (L.level ∘ tag L) P Q =
    rectLoss (stdGaussian (Space m)) (1/Real.sqrt (m+1 : ℕ)) B (L.level ∘ tag L) P Q := by
  rw [gaussian_coupling_law,rectLoss,rectLoss,integral_map (by fun_prop) (by unfold hinge; fun_prop)]
  congr 2
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [← update_apply,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),hinge,one_mul,one_div]

end
end MuonOutlier.MatchedMatrix

