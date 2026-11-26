import MuonOutlier.ProfileMatrix
import MuonOutlier.PowerRay
import MuonOutlier.SpectralMatrixLimit

/-! Power hinges on the actual sphere, including all rectangular matrix updates. -/
namespace MuonOutlier.PowerSphere
open Set Filter Real MeasureTheory ProbabilityTheory WithLp SpectralSequence SpectralBlockLaw
open MatrixBlockObjective BlockDual BlockSymmetry GaussianRecovery GaussianDirection SpectralMatrixLimit
open scoped Topology
noncomputable section
variable {J : Type*} [Fintype J]

def profile (p r : ℝ) := (max 0 (r-1))^p

theorem properties {p : ℝ} (hp : 1≤p) :
    Continuous (profile p) ∧ Monotone (profile p) ∧ ConvexOn ℝ univ (profile p) := by
  have h0 : 0<p := zero_lt_one.trans_le hp
  refine ⟨by unfold profile; fun_prop (disch := linarith),?_,⟨convex_univ,?_⟩⟩
  · intro a b hab
    exact rpow_le_rpow (le_max_left _ _) (max_le_max_left _ (sub_le_sub_right hab _)) h0.le
  · intro a _ b _ u v hu hv hsum
    let f := fun r : ℝ => max 0 (r-1)
    have hl : f (u*a+v*b) ≤ u*f a+v*f b := by
      apply max_le
      · exact add_nonneg (mul_nonneg hu (le_max_left _ _)) (mul_nonneg hv (le_max_left _ _))
      · nlinarith only [hsum,mul_le_mul_of_nonneg_left (le_max_right 0 (a-1)) hu,
          mul_le_mul_of_nonneg_left (le_max_right 0 (b-1)) hv]
    exact (rpow_le_rpow (le_max_left _ _) hl h0.le).trans
      ((convexOn_rpow hp).2 (show f a ∈ Ici 0 from (le_max_left 0 (a-1))) (show f b ∈ Ici 0 from (le_max_left 0 (b-1))) hu hv hsum)

def regime (D : Data J) (B : Budget) (p : ℝ) (hp : 1≤p) : AngularOptimum.Regime J :=
  {sphere D B with p:=p,power:=hp}

theorem sphere_integrable {n : ℕ} [NeZero n] (f : Input (Fin n) → ℝ) (hf : Continuous f) :
    Integrable f (ambientSphere n) := by
  apply (integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr
  exact (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sphere_score {m : ℕ} {p : ℝ} (hp0 : 0<p) (D : Data J) (B : Budget) (x : J → ℝ)
    (hne : ∀ j, 0 < ((D.layout (m+1)).size j)) (hB : 0 ≤ B.slope (m+1)) :
    let L := D.layout (m+1);
    -ProfileMatrix.square (ambientSphere (m+1)) (profile p) (B.slope (m+1)) (L.level ∘ tag L) (diagBy (tag L) x) =
      AngularOptimum.score p (fun n => fraction (D.layout n)) (fun n => share (D.layout n)) B.slope (m+1) x := by
  let L := D.layout (m+1)
  let (j : J) : Nonempty (Fin (L.size j)) := Fin.pos_iff_nonempty.mp (hne j)
  have hm := measurable_blockEnergy L.index
  have hmeas : Measurable (penalty p x) := by unfold penalty energy; fun_prop (disch := positivity)
  have hdist : (ambientSphere (m+1)).map (blockEnergy L.index) =
      AngularOptimum.law (fun n => fraction (D.layout n)) (m+1) := by
    rw [ambientSphere, Measure.map_map hm measurable_subtype_coe]
    change (SphereGain.uniformSphere (m+1)).map (fun z => blockEnergy L.index z.val) = _
    rw [AngularOptimum.law,actual_blockLaw L (Nat.succ_ne_zero _)]
    simpa only [Fintype.card_fin] using
      sphere_energy_law (d:=((m+1:ℕ):ℝ)) L.index (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hp (g : Space m) : profile p ‖squareAct (diagBy (tag L) x) g‖ = penalty p x (blockEnergy L.index g) := by
    rw [profile,penalty,←block_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  dsimp only
  change -ProfileMatrix.square _ _ _ (L.level ∘ tag L) (diagBy (tag L) x) = _
  rw [AngularOptimum.score_eq_expectation hp0 _ hB, ← hdist,
    integral_map hm.aemeasurable hmeas.aestronglyMeasurable,ProfileMatrix.square,trace_blocks L x]
  simp_rw [hp]
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def freeValue {n : ℕ} (p B : ℝ) (L : Layout J n) (P : Fin n → F) : EReal :=
  ⨆ Q : Fin n → F, ((-ProfileMatrix.rect (ambientSphere n) (profile p) B (L.level ∘ tag L) P Q : ℝ):EReal)

def polarValue {n : ℕ} (p B : ℝ) (L : Layout J n) (P : Fin n → F) : EReal :=
  ⨆ t : Ici (0:ℝ), ((-ProfileMatrix.rect (ambientSphere n) (profile p) B (L.level ∘ tag L) P (fun i => t.val • P i) : ℝ):EReal)

variable [Nonempty J] {Out : ℕ → Type*} [∀ n, NormedAddCommGroup (Out n)] [∀ n, InnerProductSpace ℝ (Out n)]
open GaussianOptimum
theorem eventual_values {p : ℝ} (hp : 1≤p) (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → Out n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∀ᶠ n in atTop,
      freeValue p (B.slope n) (D.layout n) (P n) =
        (AngularOptimum.optimum (regime D B p hp) univ n : ℝ) ∧
      polarValue p (B.slope n) (D.layout n) (P n) =
        (AngularOptimum.optimum (regime D B p hp) common n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), eventual_nonempty D, B.growth.eventually_ge_atTop 0,
    AngularOptimum.eventual_bddAbove (regime D B p hp) univ,
    AngularOptimum.eventual_bddAbove (regime D B p hp) common] with n hn hsize hb hfu hpo
  cases n with
  | zero => omega
  | succ m =>
    let L := D.layout (m+1)
    let f := AngularOptimum.score (regime D B p hp).p (regime D B p hp).q (regime D B p hp).sN (regime D B p hp).B (m+1)
    have hf (d : J → ℝ) : -ProfileMatrix.square (ambientSphere (m+1)) (profile p) (B.slope (m+1))
        (L.level ∘ tag L) (diagBy (tag L) d) = f d := sphere_score (zero_lt_one.trans_le hp) D B d hsize hb
    constructor
    · obtain ⟨hct,hmo,hcv⟩ := properties hp
      rw [freeValue, ProfileMatrix.optimized _ sphere_integrable (ambientSphere_invariant _) _ _ hct hmo hcv hb _ _ L.level_nonneg _ (hP _)]
      change (⨆ x : {x : J → ℝ // ∀ j, 0 ≤ x j}, ((-ProfileMatrix.square _ _ _ (L.level ∘ tag L)
        (diagBy (tag L) x.val) : ℝ):EReal)) = _
      simp_rw [hf]
      exact (free_block_sup f).trans (block_sup (mem_univ _) hfu)
    · have hr (t : Ici (0:ℝ)) : -ProfileMatrix.rect (ambientSphere (m+1)) (profile p) (B.slope (m+1))
          (L.level ∘ tag L) (P (m+1)) (fun i => t.val • P (m+1) i) = f (fun _ => t.val) := by
        rw [show (fun i => t.val • P (m+1) i) =
          (fun i => (fun _ : J => t.val) (tag L i) • P (m+1) i) from rfl,
          ProfileMatrix.aligned _ _ _ _ _ (hP _) (tag L) (fun _ => t.val)]
        exact hf _
      unfold polarValue
      change (⨆ t : Ici (0:ℝ), ((-ProfileMatrix.rect _ _ _ (L.level ∘ tag L) _ (fun i => t.val • P (m+1) i) : ℝ):EReal)) = _
      simp_rw [hr]
      exact (constant_sup f).trans (block_sup (fun _ _ => rfl) hpo)

theorem matrix_limit {p : ℝ} (hp : 1 ≤ p) (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → Out n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    FiniteLimit (fun n => freeValue p (B.slope n) (D.layout n) (P n))
      (angValue D.theta D.mass B.b) ∧
    FiniteLimit (fun n => polarValue p (B.slope n) (D.layout n) (P n)) 1 ∧
    ∃ u, AngularLimit D B u := by
  obtain ⟨u,hu,hd,hf,hg,hm,hu',hy,hzero,hthr,hlim,_⟩ :=
    AngularOptimum.angular_block_gain_and_scales (regime D B p hp)
  have hv : angValue D.theta D.mass B.b = sqrt (dualSq D.mass u) := hm.csSup_eq
  have he := eventual_values hp D B P hP
  refine ⟨finiteLimit_of_eventual_coe (he.mono fun _ h => h.1) (hv.symm ▸ hlim), ?_,
    u, ⟨hu,hd,hv,hf,hg,hm,hu',hy,hzero,hv.symm ▸ hthr⟩⟩
  apply finiteLimit_of_eventual_coe (he.mono fun _ h => h.2)
  apply AngularOptimum.optimum_converges (regime D B p hp) common_closed
    (fun _ _ => rfl) _ (sphere_common_max D B)
  intro x hx a _ i j
  exact congrArg (a * ·) (hx i j)

end
end MuonOutlier.PowerSphere
