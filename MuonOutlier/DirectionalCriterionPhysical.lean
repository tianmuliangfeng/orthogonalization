import MuonOutlier.DirectionalCriterion

namespace MuonOutlier.DirectionalCriterion
open MeasureTheory Filter Set SphereGain Selector PositiveSlope
open scoped Topology ENNReal NNReal
noncomputable section
variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "V" => Updates n F
local notation "μ" => uniformSphere n

/-- Integrability of every scalar matrix entry suffices. In particular this
holds for bounded measurable entries on the probability sphere. -/
def Entries (M : Direction n → Form F) := ∀ u v, Integrable (fun z => M z u v) μ

theorem entry_integrable_of_bounded (M : Direction n → Form F)
    (hm : ∀ u v, AEStronglyMeasurable (fun z => M z u v) μ)
    (hb : ∀ u v, ∃ C : ℝ, ∀ᵐ z ∂μ, ‖M z u v‖ ≤ C) : Entries M := by
  intro u v
  obtain ⟨C,hC⟩ := hb u v
  exact Integrable.of_bound (hm u v) C hC

omit [NeZero n] in
private theorem mixed_integrable (M : Direction n → Form F) (hi : Entries M) (Q D : V) :
    Integrable (fun z => M z (evalAt z Q) (evalAt z D)) μ := by
  have term (i j : Fin n) : Integrable (fun z => (coord i z * coord j z) * M z (Q i) (D j)) μ := by
    have hc := (coord_continuous i).mul (coord_continuous j)
    obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
    exact (hi _ _).bdd_mul hc.aestronglyMeasurable (ae_of_all _ (fun z => hC ⟨z,mem_univ _,rfl⟩))
  have expan (z : Direction n) : (M z) (evalAt z Q) (evalAt z D) =
      ∑ i, ∑ j, (coord i z * coord j z) * M z (Q i) (D j) := by
    change M z (∑ i, coord i z • Q i) (∑ j, coord j z • D j) = _
    simp [map_sum,map_smul,LinearMap.sum_apply,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  simp only [expan]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => term i j))

def integrated (M : Direction n → Form F) (h : Entries M) : Form V :=
  LinearMap.mk₂ ℝ (fun Q D => ∫ z, M z (evalAt z Q) (evalAt z D) ∂μ)
    (fun Q D Y => by simp only [map_add,LinearMap.add_apply,integral_add (mixed_integrable M h Q Y) (mixed_integrable M h D Y)])
    (fun t Q D => by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,integral_const_mul])
    (fun Q X Y => by simp only [map_add,integral_add (mixed_integrable M h Q X) (mixed_integrable M h Q Y)])
    (fun t Q D => by simp only [map_smul,smul_eq_mul,integral_const_mul])

def gradient (S : Mat n) (P : V) : V →ₗ[ℝ] ℝ where
  toFun := PolarSelector.pairing S P
  map_add' Q D := by simp [PolarSelector.pairing,inner_add_right,mul_add,Finset.sum_add_distrib]
  map_smul' t Q := by
    simp [PolarSelector.pairing,real_inner_smul_right,Finset.mul_sum,mul_left_comm]

theorem prescribed [FiniteDimensional ℝ F]
    (H : ℝ → ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c ε : ℝ} (hc : 0 < c) (he : 0 ≤ ε) (P : V) (hP : Orthonormal ℝ P)
    (G : V →ₗ[ℝ] ℝ) (M : Direction n → Form F) (h : Entries M)
    (hs : ∀ z u v, M z u v = M z v u) (hp : ∀ z u, 0 ≤ M z u u) :
    (∀ Q, objective H G (integrated M h) ε (c • P) ≤ objective H G (integrated M h) ε Q) ↔
    ∃ f : Direction n → ℝ, Integrable f μ ∧
      (∀ᵐ z ∂μ, f z ∈ Icc (leftSlope H c) (rightSlope H c)) ∧
      ∀ D, Integrable (fun z => f z * test P z D) μ ∧
        (∫ z, f z * test P z D ∂μ) =
          G D - ε*c*(∫ z, M z (action P z) (action D z) ∂μ) := by
  exact criterion H hH hm hc he P hP G (integrated M h)
    (fun Q D => integral_congr_ae (ae_of_all _ (fun z => hs z (action Q z) (action D z))))
    (fun D => integral_nonneg (fun z => hp z (action D z)))

/-- Replacing an integrable selector by a pointwise bounded measurable
representative preserves every directional moment simultaneously. -/
theorem measurable_selector {P : V} {a b : ℝ} (hab : a ≤ b) (L : V → ℝ)
    (f : Direction n → ℝ) (hf : Integrable f μ) (hb : ∀ᵐ z ∂μ, f z ∈ Icc a b)
    (h : ∀ D, Integrable (fun z => f z * test P z D) μ ∧ (∫ z, f z*test P z D ∂μ) = L D) :
    ∃ g : Direction n → ℝ, Measurable g ∧ Integrable g μ ∧ (∀ z, g z ∈ Icc a b) ∧
      ∀ D, Integrable (fun z => g z * test P z D) μ ∧ (∫ z, g z*test P z D ∂μ) = L D := by
  let g := fun z => max a (min b (hf.aemeasurable.mk f z))
  have hg : Measurable g := measurable_const.max (measurable_const.min hf.aemeasurable.measurable_mk)
  have he : f =ᵐ[μ] g := by
    filter_upwards [hf.aemeasurable.ae_eq_mk,hb] with z hz hzb
    simp [g,←hz,min_eq_right hzb.2,max_eq_right hzb.1]
  refine ⟨g,hg,hf.congr he,fun z => ⟨le_max_left ..,max_le hab (min_le_left ..)⟩,fun D => ?_⟩
  have hv := he.mono fun z hz => congrArg (· * test P z D) hz
  exact ⟨(h D).1.congr hv,(integral_congr_ae hv).symm.trans (h D).2⟩

/-- Under the factorization of the effective gradient, the feasible slopes
are exactly those of the usual box-moment problem for the shifted target. -/
theorem effective_target [FiniteDimensional ℝ F]
    (H : ℝ → ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c ε : ℝ} (hc : 0 < c) (he : 0 ≤ ε) (P : V) (hP : Orthonormal ℝ P)
    (G : V →ₗ[ℝ] ℝ) (K : Form V) (ks : ∀ X Y, K X Y = K Y X) (kp : ∀ D, 0 ≤ K D D)
    (S : Mat n) (hS : ∀ D, G D - ε*c*K P D = gradient S P D) :
    (∀ Q, objective H G K ε (c • P) ≤ objective H G K ε Q) ↔
    ∃ f : Direction n → ℝ, Measurable f ∧ (∀ z, f z ∈ Icc (leftSlope H c) (rightSlope H c)) ∧
      BoxMoment S (leftSlope H c) (rightSlope H c) f := by
  have hz := criterion H hH hm hc (le_refl (0:ℝ)) P hP (gradient S P) (0 : Form V)
    (by simp) (by simp)
  simp only [zero_mul, sub_zero] at hz
  rw [criterion H hH hm hc he P hP G K ks kp]
  simp only [hS]
  rw [← hz]
  simp only [objective,zero_div,zero_mul,add_zero]
  change (∀ Q, PolarSelector.loss H S P (fun i => c • P i) ≤ PolarSelector.loss H S P Q) ↔ _
  exact PolarSelector.kink_criterion H hH hm hc S P hP

theorem zero_left_threshold (S : Mat n) (τ : ℝ≥0) (ht : S.trace = (τ:ℝ)) (hτ : 0<τ) :
    minimum S 0 = (τ:ℝ≥0∞) * Moments.cap μ (SphereRotation.coords n) ((τ:ℝ)⁻¹ • S) := by
  simpa [adjusted] using minimum_formula S 0 τ ht hτ

end
end MuonOutlier.DirectionalCriterion
