import MuonOutlier.SelectorCriterion

/-! Prescribed polar steps with an input-dependent positive quadratic cost. -/
namespace MuonOutlier.DirectionalCriterion
open MeasureTheory Filter Set SphereGain Selector
open scoped Topology
noncomputable section
variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
abbrev Updates (n : ℕ) (F : Type*) := Fin n → F
local notation "V" => Updates n F
local notation "μ" => uniformSphere n

def evalAt (z : Direction n) : V →ₗ[ℝ] F where
  toFun Q := action Q z
  map_add' Q D := by simp [action,smul_add,Finset.sum_add_distrib]
  map_smul' t Q := by simp [action,Finset.smul_sum,smul_smul,mul_comm]

def test (P : V) (z : Direction n) : V →ₗ[ℝ] ℝ :=
  (innerSL ℝ (action P z)).toLinearMap.comp (evalAt z)

omit [NeZero n] in
theorem test_apply (P D : V) (z : Direction n) :
    test P z D = inner ℝ (action P z) (action D z) := rfl

private theorem represented [FiniteDimensional ℝ F] (P : V) (L : V →ₗ[ℝ] ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (h : ∀ D, L D ≤ ∫ z, max (a * test P z D) (b * test P z D) ∂μ) :
    ∃ f : Direction n → ℝ, Integrable f μ ∧ (∀ᵐ z ∂μ, f z ∈ Icc a b) ∧
      ∀ D, Integrable (fun z => f z * test P z D) μ ∧
        (∫ z, f z * test P z D ∂μ) = L D := by
  classical
  let e := Module.finBasis ℝ V
  let ι := Fin (Module.finrank ℝ V)
  let φ (i : ι) : C(Direction n,ℝ) := ⟨fun z => test P z (e i), by
    simp only [test_apply]
    fun_prop⟩
  let σ : FiniteMeasure (Direction n) := ⟨μ,inferInstance⟩
  let _ : IsProbabilityMeasure (σ : Measure (Direction n)) := by change IsProbabilityMeasure μ; infer_instance
  have expansion (T : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
      T x = ∑ i, x i * T (Pi.single i 1) := by
    have he : x = ∑ i, x i • (Pi.single i (1:ℝ) : ι → ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
      rw [Finset.sum_eq_single j] <;> simp_all
      exact fun b hbj hjb => (hbj hjb.symm).elim
    conv_lhs => rw [he,map_sum]
    simp
  have hsup (T : (ι → ℝ) →L[ℝ] ℝ) :
      T (fun i => L (e i)) ≤ ∫ z, max (a*T (fun i => φ i z)) (b*T (fun i => φ i z)) ∂(σ : Measure _) := by
    have H := h (∑ i : ι, T (Pi.single i 1) • e i)
    change T (fun i => L (e i)) ≤ ∫ z, max (a*T (fun i => φ i z)) (b*T (fun i => φ i z)) ∂μ
    simp only [map_sum,map_smul,smul_eq_mul] at H
    rw [expansion T (fun i => L (e i))]
    simp_rw [fun z => expansion T (fun i => φ i z)]
    simpa only [mul_comm, φ, ContinuousMap.coe_mk] using H
  obtain ⟨f,hf,hbox,hbasis⟩ := SelectorSet.affine_selector φ σ hab hsup
  change ∀ i, Integrable (fun z => f z * φ i z) μ ∧ (∫ z, f z * φ i z ∂μ) = L (e i) at hbasis
  refine ⟨f,hf,hbox,fun D => ?_⟩
  let x := e.repr D
  have hd : (∑ i : ι, x i • e i) = D := e.sum_repr D
  have hv (z : Direction n) : f z * test P z D = ∑ i : ι, x i * (f z * φ i z) := by
    conv_lhs => rw [← hd]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,φ,ContinuousMap.coe_mk]
    ac_rfl
  simp only [hv]
  have hi (i : ι) := (hbasis i).1.const_mul (x i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul, fun i => (hbasis i).2]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L hd

abbrev Form (E : Type*) [AddCommMonoid E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

def objective (H : ℝ → ℝ) (G : V →ₗ[ℝ] ℝ) (K : Form V) (ε : ℝ) (Q : V) : ℝ :=
  (∫ z, H ‖action Q z‖ ∂μ) - G Q + ε / 2 * K Q Q

/-- The first variation of the full quadratic objective is tested against
every rectangular update. The right hand side identifies the effective
gradient by every pairing, equivalently entry by entry. -/
theorem criterion [FiniteDimensional ℝ F]
    (H : ℝ → ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c ε : ℝ} (hc : 0 < c) (he : 0 ≤ ε) (P : V) (hP : Orthonormal ℝ P)
    (G : V →ₗ[ℝ] ℝ) (K : Form V) (ks : ∀ X Y, K X Y = K Y X) (kp : ∀ D, 0 ≤ K D D) :
    (∀ Q, objective H G K ε (c • P) ≤ objective H G K ε Q) ↔
    ∃ f : Direction n → ℝ, Integrable f μ ∧
      (∀ᵐ z ∂μ, f z ∈ Icc (leftSlope H c) (rightSlope H c)) ∧
      ∀ D, Integrable (fun z => f z * test P z D) μ ∧
        (∫ z, f z * test P z D ∂μ) = G D - ε*c*K P D := by
  let L : V →ₗ[ℝ] ℝ := G - (ε*c) • K P
  have hbase (z : Direction n) : ‖action (c • P) z‖ = c := by
    change ‖action (fun i => c • P i) z‖ = c
    rw [PolarSelector.action_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hc,frame_action_norm P hP,mul_one]
  have diff (D : V) (t : ℝ) :
      objective H G K ε (c • P + t • D) - objective H G K ε (c • P) =
      ((∫ z, H ‖c • action P z + t • action D z‖ ∂μ) - H c) -
        t * L D + t^2*(ε/2*K D D) := by
    have ha (z : Direction n) : action (c • P + t • D) z =
        c • action P z + t • action D z := by
      exact PolarSelector.action_perturb P D z c t
    simp only [objective,hbase,ha,integral_const,probReal_univ,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ks D P,L,LinearMap.sub_apply]
    ring
  constructor
  · intro opt
    apply represented P L (kink_order hH hm hc).2
    intro D
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hconv := (expected_right_derivative hH hm hc P D hP).add (ht0.mul_const (ε/2*K D D))
    simp only [zero_mul,add_zero] at hconv
    apply ge_of_tendsto hconv
    filter_upwards [hpos] with t ht
    have hg := sub_nonneg.mpr (opt (c • P + t • D))
    rw [diff] at hg
    change L D ≤ _ / t + t * _
    apply (mul_le_mul_iff_left₀ ht).mp
    rw [add_mul,div_mul_cancel₀ _ ht.ne']
    nlinarith
  · rintro ⟨f,hf,hbox,hrep⟩ Q
    let D := Q - c • P
    have hd : c • P + (1 : ℝ) • D = Q := by simp [D]
    have hi := (hrep Q).1.sub (hf.mul_const c)
    have hg : Integrable (fun z => f z*(test P z Q-c)) μ := by
      simp only [mul_sub]
      exact hi
    have hpp (z : Direction n) : test P z P = 1 := by
      rw [test_apply,real_inner_self_eq_norm_sq,frame_action_norm P hP,one_pow]
    have hx := (hrep P).2
    simp only [hpp,mul_one] at hx
    have hmoment : (∫ z, f z*(test P z Q-c) ∂μ) = L Q-c*L P := by
      simp only [mul_sub,integral_sub (hrep Q).1 (hf.mul_const c),integral_mul_const,(hrep Q).2,hx]
      change _ = (G Q - ε*c*K P Q) - c * (G P - ε*c*K P P)
      ring
    have hs := selector_sufficient μ hH hc f (action P) (action Q) (L Q) (c*L P)
      (hbox.mono fun z hz => ⟨(kink_order hH hm hc).1.trans hz.1,hz.1,hz.2,frame_action_norm P hP z⟩)
      hg (expected_integrable hH hm Q) hmoment
    have hdif := diff D 1
    rw [hd] at hdif
    have hact (z : Direction n) : c • action P z + (1:ℝ) • action D z = action Q z := by
      rw [← PolarSelector.action_perturb P D z c 1]
      exact congrArg (fun W => action W z) hd
    simp only [hact,one_mul,one_pow] at hdif
    have hL : L D = L Q - c*L P := by simp [D]
    rw [hL] at hdif
    linarith [mul_nonneg (div_nonneg he (by norm_num : (0:ℝ)≤2)) (kp D)]

end
end MuonOutlier.DirectionalCriterion
