import MuonOutlier.SpectralMatrixValues
import MuonOutlier.GaussianPhase

/-! At each positive width, evaluate the actual matrix objective on an
aligned block update under the two probability laws. -/
namespace MuonOutlier.SpectralMatrixLimit
open Set Filter MeasureTheory ProbabilityTheory WithLp SpectralSequence SpectralBlockLaw
open MatrixBlockObjective BlockDual BlockSymmetry GaussianRecovery GaussianDirection
open scoped Topology
noncomputable section
variable {J : Type*} [Fintype J]

theorem trace_blocks {n : ℕ} (L : Layout J n) (d : J → ℝ) :
    (∑ i, (L.level ∘ tag L) i * diagBy (tag L) d i i) = gain (share L) d := by
  rw [← L.index.sum_comp (fun i => (L.level ∘ tag L) i * diagBy (tag L) d i i)]
  rw [Fintype.sum_sigma]
  simp [tag,diagBy,share,gain,nsmul_eq_mul,mul_assoc]

theorem block_norm_sq {m : ℕ} (L : Layout J (m+1)) (d : J → ℝ) (x : Space m) :
    ‖squareAct (diagBy (tag L) d) x‖^2 = energy (blockEnergy L.index x) d := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [squareAct_diag, mul_pow]
  rw [← L.index.sum_comp (fun i => d (tag L i)^2 * x i^2), Fintype.sum_sigma]
  simp [energy,blockEnergy,tag,mul_comm,Finset.mul_sum]

theorem charged_radius {m : ℕ} (L : Layout J (m+1)) (d : J → ℝ) (x : Space m)
    (D : ℝ) (hD : 0 < D) :
    hinge (1/Real.sqrt D) ‖squareAct (diagBy (tag L) d) x‖ =
      penalty 1 d (fun j => blockEnergy L.index x j / D) := by
  have he : energy (fun j => blockEnergy L.index x j / D) d =
      energy (blockEnergy L.index x) d / D := by
    unfold energy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [penalty,he,← block_norm_sq, Real.sqrt_div' _ hD.le, Real.sqrt_sq (norm_nonneg _),Real.rpow_one]
  unfold hinge
  rw [max_comm]
  congr 2
  ring

theorem sphere_score {m : ℕ} (D : Data J) (B : Budget) (x : J → ℝ)
    (hne : ∀ j, 0 < ((D.layout (m+1)).size j)) (hB : 0 ≤ B.slope (m+1)) :
    let L := D.layout (m+1);
    -squareLoss (ambientSphere (m+1)) 1 (B.slope (m+1)) (L.level ∘ tag L) (diagBy (tag L) x) =
      AngularOptimum.score 1 (fun n => fraction (D.layout n)) (fun n => share (D.layout n)) B.slope (m+1) x := by
  let L := D.layout (m+1)
  let (j : J) : Nonempty (Fin (L.size j)) := Fin.pos_iff_nonempty.mp (hne j)
  have hm := measurable_blockEnergy L.index
  have hmeas : Measurable (penalty 1 x) := by unfold penalty energy; fun_prop
  have hdist : (ambientSphere (m+1)).map (blockEnergy L.index) =
      AngularOptimum.law (fun n => fraction (D.layout n)) (m+1) := by
    rw [ambientSphere, Measure.map_map hm measurable_subtype_coe]
    change (SphereGain.uniformSphere (m+1)).map (fun z => blockEnergy L.index z.val) = _
    rw [AngularOptimum.law,actual_blockLaw L (Nat.succ_ne_zero _)]
    simpa only [Fintype.card_fin] using
      sphere_energy_law (d:=((m+1:ℕ):ℝ)) L.index (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hp (g : Space m) : hinge 1 ‖squareAct (diagBy (tag L) x) g‖ = penalty 1 x (blockEnergy L.index g) := by
    simpa using charged_radius L x g 1 zero_lt_one
  dsimp only
  change -squareLoss _ _ _ (L.level ∘ tag L) (diagBy (tag L) x) = _
  rw [AngularOptimum.score_eq_expectation zero_lt_one _ hB, ← hdist,
    integral_map hm.aemeasurable hmeas.aestronglyMeasurable,squareLoss,trace_blocks L x]
  simp_rw [hp]
  ring

theorem gaussian_score {m : ℕ} (D : Data J) (B : Budget) (x : J → ℝ)
    (hne : ∀ j, 0 < ((D.layout (m+1)).size j)) (hB : 0 ≤ B.slope (m+1)) :
    let L := D.layout (m+1);
    -squareLoss (stdGaussian (Space m)) (1/Real.sqrt ((m+1:ℕ):ℝ)) (B.slope (m+1))
      (L.level ∘ tag L) (diagBy (tag L) x) =
      GaussianOptimum.score 1 (fun n => fraction (D.layout n)) (fun n => share (D.layout n)) B.slope (m+1) x := by
  let L := D.layout (m+1)
  let N := ((m+1:ℕ):ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  let (j : J) : Nonempty (Fin (L.size j)) := Fin.pos_iff_nonempty.mp (hne j)
  let U := fun g : Space m => fun j => blockEnergy L.index g j / N
  have hm : Measurable U := measurable_pi_iff.mpr (fun j =>
    ((measurable_pi_apply j).comp (measurable_blockEnergy L.index)).div_const _)
  have hmeas : Measurable (penalty 1 x) := by unfold penalty energy; fun_prop
  have hdist : (stdGaussian (Space m)).map U =
      BlockProbability.blockLaw N (fraction L) (fun _ => N/2) := by
    rw [actual_blockLaw L (Nat.succ_ne_zero _)]
    simpa only [Fintype.card_fin] using gaussian_energy_law (d:=N) L.index hn
  dsimp only
  change -squareLoss _ (1/Real.sqrt N) _ (L.level ∘ tag L) (diagBy (tag L) x) = _
  rw [GaussianPhase.score_eq_expectation zero_lt_one _ hB]
  change _ = gain (share L) x - _ * ∫ z, penalty 1 x z ∂BlockProbability.blockLaw N (fraction L) (fun _ => N/2)
  rw [← hdist,integral_map hm.aemeasurable hmeas.aestronglyMeasurable,squareLoss,trace_blocks L x]
  simp_rw [charged_radius L x _ N hn]
  ring

end
end MuonOutlier.SpectralMatrixLimit
