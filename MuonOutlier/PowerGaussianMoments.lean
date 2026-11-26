import MuonOutlier.PowerSphere

/-! Polynomial growth of the power hinge supplies the finite Gaussian moments required
by the rectangular matrix reduction. -/
namespace MuonOutlier.PowerGaussian
open Filter Set Real MeasureTheory ProbabilityTheory WithLp MatrixBlockObjective
open PowerSphere
open scoped Topology
noncomputable section
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def cost (p k t : ℝ) := profile p (k*t)

theorem properties {p k : ℝ} (hp : 1≤p) (hk : 0≤k) :
    Continuous (cost p k) ∧ Monotone (cost p k) ∧ ConvexOn ℝ univ (cost p k) := by
  obtain ⟨hc,hm,hv⟩ := PowerSphere.properties hp
  refine ⟨hc.comp (continuous_const.mul continuous_id), fun a b h => hm (mul_le_mul_of_nonneg_left h hk),convex_univ,?_⟩
  intro a _ b _ u v hu hv' huv
  change profile p (k*(u*a+v*b)) ≤ _
  rw [show k*(u*a+v*b)=u*(k*a)+v*(k*b) by ring]
  exact hv.2 (mem_univ (k*a)) (mem_univ (k*b)) hu hv' huv

theorem rect_integrable {p k : ℝ} (hp : 1≤p) (hk : 0≤k) (Q : ι → F) :
    Integrable (fun x => cost p k ‖act Q x‖) (stdGaussian (Input ι)) := by
  let C := ∑ i, ‖Q i‖
  have h0 := zero_lt_one.trans_le hp
  have hc : 0≤C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hi : Integrable (fun x : Input ι => ‖x‖^p) (stdGaussian (Input ι)) := by
    simpa [ENNReal.toReal_ofReal h0.le] using
      (IsGaussian.memLp_id (stdGaussian (Input ι)) (ENNReal.ofReal p) ENNReal.ofReal_ne_top).integrable_norm_rpow'
  apply (hi.const_mul ((k*C)^p)).mono' (((properties hp hk).1.comp (act_continuous _).norm).aestronglyMeasurable)
  filter_upwards with x
  have hb : ‖act Q x‖ ≤ ‖x‖*C := by
    unfold act C
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _))
  rw [show (k*C)^p*‖x‖^p=(k*C*‖x‖)^p from (Real.mul_rpow (mul_nonneg hk hc) (norm_nonneg _)).symm]
  change ‖(max 0 (k*‖act Q x‖-1))^p‖ ≤ _
  rw [Real.norm_of_nonneg (rpow_nonneg (le_max_left _ _) _)]
  apply rpow_le_rpow (le_max_left _ _) _ h0.le
  apply max_le (mul_nonneg (mul_nonneg hk hc) (norm_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_left hb hk]

theorem square_integrable {p k : ℝ} (hp : 1≤p) (hk : 0≤k) (A : ι → ι → ℝ) :
    Integrable (fun x => cost p k ‖squareAct A x‖) (stdGaussian (Input ι)) := by
  simp_rw [squareAct_columns]
  exact rect_integrable hp hk _

end
end MuonOutlier.PowerGaussian
