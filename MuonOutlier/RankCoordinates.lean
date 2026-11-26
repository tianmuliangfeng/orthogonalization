import MuonOutlier.BetaMatrixThreshold
import MuonOutlier.ShellMatrix
import MuonOutlier.RankRay

/-! In a right singular basis, the active left singular frame identifies
the compact polar map and its exact beta projection law. -/
namespace MuonOutlier.RankCoordinates
open SphereGain ShellMatrix MeasureTheory ProbabilityTheory Real Set BetaMatrix
open scoped BigOperators Topology
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def compactMap (A : Finset (Fin n)) (p : Fin n → F) : E n →L[ℝ] F :=
  ∑ i∈A, (EuclideanSpace.proj i).smulRight (p i)

theorem partial_apply (A : Finset (Fin n)) (p : Fin n → F) (z : Direction n) :
    compactMap A p z.val = ∑ i∈A, coord i z • p i := by simp [compactMap,coord]

theorem partial_norm (A : Finset (Fin n)) (p : Fin n → F) (hp : Orthonormal ℝ (fun i : A => p i.val))
    (z : Direction n) : ‖compactMap A p z.val‖ = sqrt (energy A z) := by
  rw [partial_apply]
  have hs : (∑ i∈A, coord i z • p i) = ∑ i : A, coord i.val z • p i.val :=
    (Finset.sum_attach A _).symm
  rw [hs,←sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _),←real_inner_self_eq_norm_sq,
    hp.inner_sum _ _ Finset.univ,sq_sqrt (show 0≤energy A z from Finset.sum_nonneg (fun i _=>sq_nonneg (coord i z)))]
  simpa [energy,sq] using Finset.sum_attach A (fun i => coord i z*coord i z)

theorem projection_law {m : ℕ} {I : Fin 2 → Type*} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (e : (Σ j,I j) ≃ Fin (m+1)) : (uniformSphere (m+1)).map (energy (upperBlock e)) =
      betaMeasure ((Fintype.card (I 0):ℝ)/2) ((Fintype.card (I 1):ℝ)/2) := by
  convert BetaRatio.sphere_projection e using 1
  congr 1;funext z;simp [energy,upperBlock,SpectralBlockLaw.blockEnergy,coord]

theorem no_kink {A : Finset (Fin n)} {a b : ℝ}
    (H : (uniformSphere n).map (energy A)=betaMeasure a b) (p : Fin n → F)
    (hp : Orthonormal ℝ (fun i : A => p i.val)) {c t : ℝ} (_hc : 0<c) (ht : 0<t) :
    ∀ᵐ z ∂uniformSphere n, ‖(t • compactMap A p) z.val‖≠c := by
  have : NullSingletonClass (betaMeasure a b) := by unfold betaMeasure;infer_instance
  have he : ∀ᵐ u ∂(uniformSphere n).map (energy A), u ≠ (c/t)^2 := H ▸ Measure.ae_ne _ _
  have hne := (ae_map_iff (energy_continuous A).measurable.aemeasurable
    (measurableSet_singleton _).compl).mp he
  filter_upwards [hne] with z hz
  simp only [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ht,partial_norm A p hp]
  intro heq
  have hp0 : 0≤energy A z := Finset.sum_nonneg (fun i _=>sq_nonneg (coord i z))
  apply hz
  calc
    _ = (sqrt (energy A z))^2 := (sq_sqrt hp0).symm
    _ = _ := by congr 1; exact (eq_div_iff ht.ne').mpr (by linarith)

def factor (c t u : ℝ) := if c<t*sqrt u then (sqrt u)⁻¹ else 0

theorem factor_measurable (c t : ℝ) : Measurable (factor c t) := by
  unfold factor; apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

theorem factor_bound {c t : ℝ} (hc : 0<c) (ht : 0<t) (u : ℝ) : |factor c t u| ≤ t/c := by
  by_cases h : c<t*sqrt u
  · have hs : 0<sqrt u := pos_of_mul_pos_right (hc.trans h) ht.le
    rw [factor,ite_eq_left h,abs_of_pos (inv_pos.mpr hs),inv_le_comm₀ hs (div_pos ht hc)]
    rw [inv_div];exact ((div_lt_iff₀ ht).mpr (by linarith)).le
  · simp [factor,h,(div_pos ht hc).le]

theorem entries_integrable [NeZero n] (A : Finset (Fin n)) {c t : ℝ} (hc : 0<c) (ht : 0<t) (i j : Fin n) :
    Integrable (fun z => weight A (factor c t) z * coord i z * coord j z) (uniformSphere n) := by
  apply (integrable_const (t/c)).mono' _ _
  · exact ((((factor_measurable c t).comp (energy_continuous A).measurable).mul
      (by fun_prop : Measurable (coord i))).mul (by fun_prop : Measurable (coord j))).aestronglyMeasurable
  · filter_upwards [] with z
    have hh i : |coord i z| ≤ 1 := by
      simpa [coord,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp z.property] using PiLp.norm_apply_le z.val i
    rw [Real.norm_eq_abs,abs_mul,abs_mul,weight,Function.comp_apply]
    calc _ ≤ (t/c)*1*1 := mul_le_mul (mul_le_mul (factor_bound hc ht _) (hh _) (abs_nonneg _) (div_pos ht hc).le) (hh _) (abs_nonneg _) (by positivity)
         _ = _ := by ring

theorem active_entry [NeZero n] (A : Finset (Fin n)) {c t : ℝ} (hc : 0<c) (ht : 0<t)
    {i : Fin n} (hi : i∈A) : entry A (factor c t) i i =
      (∫ z, (if c<t*sqrt (energy A z) then sqrt (energy A z) else 0) ∂uniformSphere n) / A.card := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i,hi⟩))]
  have H : (∫ z, weight A (factor c t) z * energy A z ∂uniformSphere n) =
      ∑ j∈A, entry A (factor c t) j j := by
    unfold energy entry
    simp only [Finset.mul_sum,sq,← mul_assoc,integral_finsetSum _ (fun j _ => entries_integrable A hc ht j j)]
  have hh (z : Direction n) : weight A (factor c t) z * energy A z =
      (if c<t*sqrt (energy A z) then sqrt (energy A z) else 0) := by
    unfold weight factor;dsimp only [Function.comp_apply]
    split_ifs with h
    · have hpos : 0<sqrt (energy A z) := pos_of_mul_pos_right (hc.trans h) ht.le
      rw [inv_mul_eq_iff_eq_mul₀ hpos.ne',←sq]
      exact (sq_sqrt (show 0≤energy A z from Finset.sum_nonneg fun j _ => sq_nonneg (coord j z))).symm
    · simp
  rw [←funext hh,H]
  calc _ = ∑ j∈A, entry A (factor c t) i i := by simp [mul_comm]
       _ = _ := Finset.sum_congr rfl fun j hj => diagonal_equal A (factor_measurable _ _) ⟨fun _=>hj,fun _=>hi⟩
end
end MuonOutlier.RankCoordinates
