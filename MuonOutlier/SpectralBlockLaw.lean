import MuonOutlier.GaussianDirection
import MuonOutlier.AngularProbability
import MuonOutlier.GammaSums

/-! Pushforwards of the actual Gaussian and Haar laws under block-energy
measurements in any finite partition of the input coordinate frame. -/
namespace MuonOutlier.SpectralBlockLaw
open MeasureTheory ProbabilityTheory Set WithLp GaussianDirection AngularProbability SphereGain
open scoped ENNReal
noncomputable section
variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
variable {m : ℕ} (e : (Σ j, I j) ≃ Fin (m+1))

def flatten (x : ∀ j, I j → ℝ) (i : Fin (m+1)) : ℝ := Sigma.uncurry x (e.symm i)

omit [Fintype J] [∀ j, Fintype (I j)] in
theorem flatten_apply (x : ∀ j, I j → ℝ) (j : J) (i : I j) :
    flatten e x (e ⟨j,i⟩) = x j i := by
  unfold flatten
  rw [e.symm_apply_apply]
  rfl

omit [Fintype J] [∀ j, Fintype (I j)] in
theorem flatten_measurable : Measurable (flatten e) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply (e.symm i).2).comp (measurable_pi_apply (e.symm i).1)

theorem flatten_gaussian :
    (Measure.pi (fun j => Measure.pi (fun _ : I j => gaussianReal 0 1))).map (flatten e) =
      Measure.pi (fun _ : Fin (m+1) => gaussianReal 0 1) := by
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply (flatten_measurable e) (MeasurableSet.univ_pi hS)]
  have pre : (flatten e) ⁻¹' (univ.pi S) =
      univ.pi (fun j => univ.pi (fun i : I j => S (e ⟨j,i⟩))) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h j i
      simpa only [flatten_apply] using h (e ⟨j,i⟩)
    · intro h i
      have hi := h (e.symm i).1 (e.symm i).2
      change flatten e x i ∈ S (e (e.symm i)) at hi
      rwa [e.apply_symm_apply] at hi
  rw [pre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_sigma (fun a : Sigma I => gaussianReal 0 1 (S (e a)))]
  exact e.prod_comp (fun i => gaussianReal 0 1 (S i))

def blockEnergy (x : Space m) (j : J) : ℝ := ∑ i : I j, (x (e ⟨j,i⟩))^2

omit [Fintype J] in
theorem measurable_blockEnergy : Measurable (blockEnergy e) := by unfold blockEnergy; fun_prop

theorem total_blockEnergy (x : Space m) : total (blockEnergy e x) = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold total blockEnergy
  rw [← Fintype.sum_sigma (fun a : Sigma I => x (e a)^2)]
  exact e.sum_comp (fun i => (x i)^2)

theorem normalized_direction_energy (x : Space m) (d : ℝ) (hd : d ≠ 0) :
    blockEnergy e (direction x) = proportions (fun j => blockEnergy e x j / d) := by
  funext j
  have h : total (fun j => blockEnergy e x j / d) = ‖x‖^2 / d := by
    rw [total, ← Finset.sum_div, ← total_blockEnergy e x]
    rfl
  unfold proportions
  rw [h]
  simp only [blockEnergy, direction, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
  rw [div_div_div_cancel_right₀ hd, div_eq_mul_inv]
  ring

variable [∀ j, Nonempty (I j)]

theorem gaussian_energy_law {d : ℝ} (hd : 0 < d) :
    (stdGaussian (Space m)).map (fun x j => blockEnergy e x j / d) =
      Measure.pi (fun j => gammaMeasure (Fintype.card (I j)/2) (d/2)) := by
  let T := (toLp 2) ∘ flatten e
  have hm := (PiLp.volume_preserving_toLp (Fin (m+1))).measurable
  have ht : (Measure.pi (fun j => Measure.pi (fun _ : I j => gaussianReal 0 1))).map T =
      stdGaussian (Space m) := by
    rw [← map_pi_eq_stdGaussian, ← flatten_gaussian e, Measure.map_map hm (flatten_measurable e)]
  have he : (fun x j => blockEnergy e x j / d) ∘ T =
      fun x j => (∑ i : I j, (x j i)^2) / d := by
    funext x j
    simp [T,blockEnergy,Function.comp_def,flatten_apply]
  rw [← ht, Measure.map_map _ (hm.comp (flatten_measurable e)), he]
  · exact GammaSums.normalized_block_energy_law I d hd
  · unfold blockEnergy
    fun_prop

theorem sphere_energy_law {d : ℝ} (hd : 0 < d) :
    (uniformSphere (m+1)).map (fun z => blockEnergy e z.val) =
      (Measure.pi (fun j => gammaMeasure (Fintype.card (I j)/2) (d/2))).map proportions := by
  rw [show (fun z : Direction (m+1) => blockEnergy e z.val) =
    (blockEnergy e) ∘ Subtype.val from rfl, ← Measure.map_map (measurable_blockEnergy e) measurable_subtype_coe]
  rw [← standard_direction_uniform, Measure.map_map (measurable_blockEnergy e) (direction_measurable m)]
  rw [← gaussian_energy_law e hd, Measure.map_map measurable_proportions]
  · apply Measure.map_congr
    exact ae_of_all _ (fun x => normalized_direction_energy e x d hd.ne')
  · unfold blockEnergy
    fun_prop

end
end MuonOutlier.SpectralBlockLaw
