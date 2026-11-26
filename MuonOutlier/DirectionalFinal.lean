import MuonOutlier.DirectionalShell
import MuonOutlier.DirectionalPhysical

/-! Proposition A.2 for the actual matrix problems with the three input laws. -/
namespace MuonOutlier.DirectionalFinal
open Filter Real Set MeasureTheory ProbabilityTheory DirectionalPhysical DirectionalLaws
  DirectionalBlock MatrixBlockObjective SpectralSequence SpectralMatrixLimit BlockDual
  ShellMatrix MatchedMatrix
open scoped Topology BigOperators
noncomputable section

inductive Law where
  | sphere | matchedShell | gaussian

def inputs (law : Law) (n : ℕ) : Measure (Input (Fin n)) :=
  match law with
  | .sphere => ambientSphere n
  | .matchedShell => shellLaw (matchedCoupling n)
  | .gaussian => shellLaw (gaussianCoupling n)

def feasibleEnergies {J : Type*} [Fintype J] (law : Law) (θ : J → ℝ) (b : ℝ) :=
  match law with
  | .sphere | .matchedShell => angularSet θ b
  | .gaussian => gaussianSet θ b

theorem properties (law : Law) {n : ℕ} [NeZero n] :
    IsProbabilityMeasure (inputs law n) ∧ Invariant (inputs law n) ∧
      ∀ i, (∫ x : Input (Fin n), (x i)^2 ∂inputs law n) = (n:ℝ)⁻¹ := by
  have hp (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h : (∫ r, r^2 ∂ρ)=1) :
      let μ := shellLaw (ρ.prod (SphereGain.uniformSphere n))
      IsProbabilityMeasure μ ∧ Invariant μ ∧ ∀ i, (∫ x : Input (Fin n), (x i)^2 ∂μ)=(n:ℝ)⁻¹ :=
    ⟨(Measure.isProbabilityMeasure_map_iff
      (show Measurable (fun w : Pair n => w.1 • w.2.val) by fun_prop).aemeasurable).mpr inferInstance,
      product_invariant ρ,product_moment ρ h⟩
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases law with
  | sphere => exact ⟨inferInstanceAs (IsProbabilityMeasure (ambientSphere n)),ambientSphere_invariant _,sphere_moment⟩
  | matchedShell =>
    let _ : IsProbabilityMeasure (uniformRadialLaw n) := RadialMoments.uniformShell_probability _ (width_pos hn)
    exact hp _ ((equal_radial_moments hn).2.1.trans (radial_second _ hn))
  | gaussian =>
    let _ : IsProbabilityMeasure (gaussianRadialLaw n) :=
      (Measure.isProbabilityMeasure_map_iff (show Measurable (@normalRadius n) by unfold normalRadius; fun_prop).aemeasurable).mpr inferInstance
    exact hp _ (radial_second _ hn)

variable {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

theorem matrix_limits (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n))
    (wN : ℕ → J → ℝ) (w : J → ℝ) (hw : ∀ j, Tendsto (fun n => wN n j) atTop (𝓝 (w j)))
    (hn : ∀ᶠ n in atTop, ∀ j, 0 ≤ wN n j) (law : Law) (ray : Bool) :
    FiniteLimit (fun n => value (inputs law n) (B.slope n) (D.layout n) (P n) (wN n) ray)
      (limitValue D.mass (fun j => 2*w j*D.theta j) (feasibleEnergies law D.theta B.b) (domain J ray)) := by
  cases law with
  | sphere => exact sphere_limit D B P hP wN w hw hn ray
  | gaussian => exact gaussian_limit D B P hP wN w hw hn ray
  | matchedShell =>
    apply DirectionalShell.matched_limit D.layout P hP B wN w hw hn ray
    intro B' he u hu hun
    exact he ▸ sphere_limit D B' P hP u w hu hun ray

def gap (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n) (w : J → ℝ) (law : Law) (n : ℕ) :=
  (value (inputs law n) (B.slope n) (D.layout n) (P n) w false).toReal -
    (value (inputs law n) (B.slope n) (D.layout n) (P n) w true).toReal

/-- The coefficient in the directional penalty is εdⱼ/2. Both sides of the
gap optimize over actual matrices, with eventual finiteness in matrix_limits. -/
theorem limiting_gaps (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n))
    {ε : ℝ} (hε : 0 ≤ ε) (d : J → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hsmall : ∀ j, ε*D.theta j*d j < D.mass j) :
    ∃! H, 1 ≤ H ∧ radialRate H = B.b ∧
      ∀ law : Law, Tendsto (gap D B P (fun j => ε*d j/2) law) atTop (𝓝 0) ↔
        match law with
        | .sphere | .matchedShell => angularRate D.theta (shifted D.mass (fun j => ε*D.theta j*d j) 1) ≤ B.b
        | .gaussian => shifted D.mass (fun j => ε*D.theta j*d j) (sqrt (1/H)) = D.theta := by
  obtain ⟨H,⟨hH,he⟩,hu⟩ := GaussianPhase.radial_root B.nonneg
  refine ⟨H,⟨hH,he,?_⟩,fun h hh => hu h ⟨hh.1,hh.2.1⟩⟩
  intro law
  let k := fun j => ε*D.theta j*d j
  have hk j : 0≤ k j := mul_nonneg (mul_nonneg hε (D.theta_pos j).le) (hd j)
  have hv (r : Bool) := (matrix_limits D B P hP (fun _ j => ε*d j/2) _ (fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ j => div_nonneg (mul_nonneg hε (hd j)) (by norm_num)) law r).2
  have hek : (fun j => 2*(ε*d j/2)*D.theta j) = k := by funext j; dsimp [k]; ring
  have hz := (hv false).sub (hv true)
  rw [hek] at hz
  have hiff : Tendsto (gap D B P (fun j => ε*d j/2) law) atTop (𝓝 0) ↔
      limitValue D.mass k (feasibleEnergies law D.theta B.b) univ -
        limitValue D.mass k (feasibleEnergies law D.theta B.b) GaussianOptimum.common = 0 :=
    ⟨fun h => tendsto_nhds_unique hz h, fun h => h ▸ hz⟩
  rw [hiff]
  cases law with
  | sphere | matchedShell => exact angular_gap_iff (sum_mass D) D.theta_pos (sum_theta D) B.nonneg hk hsmall
  | gaussian =>
    rw [←he]
    exact gaussian_gap_iff (sum_mass D) D.theta_pos (sum_theta D) hH hk hsmall

end
end MuonOutlier.DirectionalFinal
