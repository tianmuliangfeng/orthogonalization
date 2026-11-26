import MuonOutlier.PowerGaussianMoments

/-! Power-hinge costs on normalized Gaussian inputs, evaluated before passage to block limits. -/
namespace MuonOutlier.PowerGaussian
open Set Filter Real MeasureTheory ProbabilityTheory WithLp SpectralSequence SpectralBlockLaw
open MatrixBlockObjective BlockDual BlockSymmetry GaussianRecovery GaussianDirection SpectralMatrixLimit GaussianOptimum
open scoped Topology
noncomputable section
variable {J : Type*} [Fintype J]

def regime (D : Data J) (B : Budget) (p : ℝ) (hp : 1≤p) : GaussianOptimum.Regime J :=
  {gauss D B with p:=p,power:=hp}

theorem physical_score {m : ℕ} {p : ℝ} (hp : 1≤p) (D : Data J) (B : Budget) (x : J → ℝ)
    (hne : ∀ j, 0 < ((D.layout (m+1)).size j)) (hB : 0 ≤ B.slope (m+1)) :
    let L := D.layout (m+1);
    -ProfileMatrix.square (stdGaussian (Space m)) (cost p (1/Real.sqrt ((m+1:ℕ):ℝ))) (B.slope (m+1))
      (L.level ∘ tag L) (diagBy (tag L) x) =
      GaussianOptimum.score p (fun n => fraction (D.layout n)) (fun n => share (D.layout n)) B.slope (m+1) x := by
  let L := D.layout (m+1)
  let N := ((m+1:ℕ):ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  let (j : J) : Nonempty (Fin (L.size j)) := Fin.pos_iff_nonempty.mp (hne j)
  let U := fun g : Space m => fun j => blockEnergy L.index g j / N
  have hm : Measurable U := measurable_pi_iff.mpr (fun j =>
    ((measurable_pi_apply j).comp (measurable_blockEnergy L.index)).div_const _)
  have hmeas : Measurable (penalty p x) := by unfold penalty energy; fun_prop (disch := exact zero_lt_one.trans_le hp)
  have hdist : (stdGaussian (Space m)).map U =
      BlockProbability.blockLaw N (fraction L) (fun _ => N/2) := by
    rw [actual_blockLaw L (Nat.succ_ne_zero _)]
    simpa only [Fintype.card_fin] using gaussian_energy_law (d:=N) L.index hn
  dsimp only
  change -ProfileMatrix.square _ (cost p (1/Real.sqrt N)) _ (L.level ∘ tag L) (diagBy (tag L) x) = _
  rw [GaussianPhase.score_eq_expectation (zero_lt_one.trans_le hp) _ hB]
  change _ = gain (share L) x - _ * ∫ z, penalty p x z ∂BlockProbability.blockLaw N (fraction L) (fun _ => N/2)
  rw [← hdist,integral_map hm.aemeasurable hmeas.aestronglyMeasurable,ProfileMatrix.square,trace_blocks L x]
  have hc g : cost p (1/Real.sqrt N) ‖squareAct (diagBy (tag L) x) g‖ = penalty p x (U g) := by
    have H := charged_radius L x g N hn
    unfold hinge penalty at H
    rw [Real.rpow_one,max_comm] at H
    exact congrArg (fun t : ℝ => t^p) H
  simp_rw [hc]
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def freeValue {n : ℕ} (p B : ℝ) (L : Layout J n) (P : Fin n → F) : EReal :=
  ⨆ Q : Fin n → F, ((-ProfileMatrix.rect (stdGaussian (Input (Fin n))) (cost p (1/sqrt n)) B (L.level ∘ tag L) P Q : ℝ):EReal)

def polarValue {n : ℕ} (p B : ℝ) (L : Layout J n) (P : Fin n → F) : EReal :=
  ⨆ t : Ici (0:ℝ), ((-ProfileMatrix.rect (stdGaussian (Input (Fin n))) (cost p (1/sqrt n)) B (L.level ∘ tag L) P (fun i => t.val • P i) : ℝ):EReal)

variable [Nonempty J] {Out : ℕ → Type*} [∀ n, NormedAddCommGroup (Out n)] [∀ n, InnerProductSpace ℝ (Out n)]
theorem eventual_values {p : ℝ} (hp : 1≤p) (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → Out n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∀ᶠ n in atTop,
      freeValue p (B.slope n) (D.layout n) (P n) =
        (optimum (regime D B p hp) univ n : ℝ) ∧
      polarValue p (B.slope n) (D.layout n) (P n) =
        (optimum (regime D B p hp) common n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), eventual_nonempty D, B.growth.eventually_ge_atTop 0,
    eventual_bddAbove (regime D B p hp) univ, eventual_bddAbove (regime D B p hp) common] with n hn hsize hb hfu hpo
  cases n with
  | zero => omega
  | succ m =>
    let L := D.layout (m+1)
    let μ := stdGaussian (Input (Fin (m+1)))
    let r := 1/Real.sqrt ((m+1:ℕ):ℝ)
    let f := score (regime D B p hp).p (regime D B p hp).q (regime D B p hp).sN (regime D B p hp).B (m+1)
    have hf (d : J → ℝ) : -ProfileMatrix.square μ (cost p r) (B.slope (m+1))
        (L.level ∘ tag L) (diagBy (tag L) d) = f d := physical_score hp D B d hsize hb
    constructor
    · have hr0 : 0≤r := by dsimp [r]; positivity
      obtain ⟨hc,hm,hcv⟩ := properties hp hr0
      rw [freeValue,ProfileMatrix.optimized_integrable _ standard_invariant (cost p r) _ (square_integrable hp hr0)
        (rect_integrable hp hr0) hc hm hcv hb _ _ L.level_nonneg _ (hP _)]
      change (⨆ x : {x : J → ℝ // ∀ j, 0 ≤ x j}, ((-ProfileMatrix.square μ (cost p r) _ (L.level ∘ tag L)
        (diagBy (tag L) x.val) : ℝ):EReal)) = _
      simp_rw [hf]
      exact (free_block_sup f).trans (block_sup (mem_univ _) hfu)
    · have hr (t : Ici (0:ℝ)) : -ProfileMatrix.rect μ (cost p r) (B.slope (m+1))
          (L.level ∘ tag L) (P (m+1)) (fun i => t.val • P (m+1) i) = f (fun _ => t.val) := by
        rw [show (fun i => t.val • P (m+1) i) =
          (fun i => (fun _ : J => t.val) (tag L i) • P (m+1) i) from rfl,
          ProfileMatrix.aligned _ _ _ _ _ (hP _) (tag L) (fun _ => t.val)]
        exact hf _
      unfold polarValue
      change (⨆ t : Ici (0:ℝ), ((-ProfileMatrix.rect μ (cost p r) _ (L.level ∘ tag L) _ (fun i => t.val • P (m+1) i) : ℝ):EReal)) = _
      simp_rw [hr]
      exact (constant_sup f).trans (block_sup (fun _ _ => rfl) hpo)

end
end MuonOutlier.PowerGaussian
