import MuonOutlier.DirectionalShellCore
import MuonOutlier.DirectionalLaws

/-! Transfer from spherical values to the moment-matched thin shell for
both choices of the update set. -/
namespace MuonOutlier.DirectionalShell
open MeasureTheory Filter Set SphereGain ShellMatrix SpectralSequence MatrixBlockObjective
  SpectralMatrixLimit MatchedMatrix BlockSymmetry RadialMoments
open scoped Topology
noncomputable section
variable {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n : ℕ} [NeZero n]

omit [DecidableEq J] [NeZero n] in
private theorem reduced (ν : Measure (Pair n)) (L : Layout J n) (P : Fin n → F) (hP : Orthonormal ℝ P)
    (R : Pair n → ℝ) (hmR : Measurable R) (hR : 0 ≤ᵐ[ν] R)
    (w : J → ℝ) (B : ℝ) (ray : Bool) :
    supGain ν L P R B w ray =
      ⨆ d : scales ray, ((-squareLoss (inputLaw ν R) 1 B (L.level ∘ tag L) (diagBy (tag L) d.val)
        - DirectionalLaws.coeff L w d.val : ℝ):EReal) := by
  apply iSup_congr
  intro d
  unfold gain
  rw [show field n = (fun z : Pair n => z.2.val) from rfl, gain_cols L P _ R hmR hR B]
  simp only [blockMap,cols_update,rectLoss_block _ _ _ _ _ hP]
  rfl

theorem matched_sandwich (L : Layout J n) (P : Fin n → F) (hP : Orthonormal ℝ P)
    (hl : 0 < lowerRadius n) {B : ℝ} (hB : 0 ≤ B) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) (ray : Bool) :
    DirectionalLaws.value (ambientSphere n) (upperRadius n*B) L P (fun j => w j/upperRadius n) ray / (upperRadius n:EReal)
      ≤ DirectionalLaws.value (shellLaw (matchedCoupling n)) B L P w ray ∧
      DirectionalLaws.value (shellLaw (matchedCoupling n)) B L P w ray ≤
      DirectionalLaws.value (ambientSphere n) (lowerRadius n*B) L P (fun j => w j/lowerRadius n) ray / (lowerRadius n:EReal) := by
  obtain ⟨hν,hu,hle,hbound⟩ := actual_shell_bounds (NeZero.pos n)
  let _ : IsProbabilityMeasure (uniformRadialLaw n) := uniformShell_probability _ (width_pos (NeZero.pos n))
  let _ : IsProbabilityMeasure (matchedCoupling n) := hν
  let _ : IsProbabilityMeasure (shellLaw (matchedCoupling n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun z : Pair n => z.1 • z.2.val) (matchedCoupling n) by fun_prop)).mpr hν
  have hr : 0 ≤ᵐ[matchedCoupling n] (Prod.fst : Pair n → ℝ) := hbound.mono fun _ x => hl.le.trans x.1
  have hm := DirectionalLaws.product_moment (n:=n) (uniformRadialLaw n)
    ((equal_radial_moments (NeZero.pos n)).2.1.trans (radial_second n (NeZero.pos n)))
  have hsh := DirectionalLaws.finite_values (μ:=shellLaw (matchedCoupling n)) (DirectionalLaws.product_invariant (n:=n) (uniformRadialLaw n))
    hm hB L P hP w hw ray
  have eR : supGain (matchedCoupling n) L P Prod.fst B w ray =
      DirectionalLaws.value (shellLaw (matchedCoupling n)) B L P w ray :=
    (reduced _ L P hP Prod.fst measurable_fst hr w B ray).trans hsh.symm
  have eS (r : ℝ) (hr : 0<r) :
      supGain (matchedCoupling n) L P (fun _=>1) (r*B) (fun j => w j/r) ray =
      DirectionalLaws.value (ambientSphere n) (r*B) L P (fun j => w j/r) ray := by
    rw [reduced _ L P hP _ measurable_const (ae_of_all _ fun _ => zero_le_one),unitLaw hu]
    exact (DirectionalLaws.finite_values (ambientSphere_invariant n) DirectionalLaws.sphere_moment
      (mul_nonneg hr.le hB) L P hP (fun j=>w j/r) (fun j=>div_nonneg (hw j) hr.le) ray).symm
  have h := finite_sandwich (matchedCoupling n) L P hl hle hbound hB w ray
  rwa [eR,eS _ (hl.trans_le hle),eS _ hl] at h

variable {Y : ℕ → Type*} [∀ m, NormedAddCommGroup (Y m)] [∀ m, InnerProductSpace ℝ (Y m)]

/-- The endpoint budgets diverge at the same exponential rate. The
quadratic weights divided by either endpoint converge to the original
weights, so both normalized spherical bounds have the same limit. -/
theorem matched_limit (L : ∀ n, Layout J n) (P : ∀ n, Fin n → Y n)
    (hP : ∀ n, Orthonormal ℝ (P n)) (B : Budget) (wN : ℕ → J → ℝ) (w : J → ℝ)
    (hw : ∀ j, Tendsto (fun n => wN n j) atTop (𝓝 (w j))) (hnw : ∀ᶠ n in atTop, ∀ j, 0 ≤ wN n j)
    (ray : Bool) (v : ℝ)
    (sphere : ∀ (B' : Budget), B'.b = B.b → ∀ wN : ℕ → J → ℝ,
      (∀ i, Tendsto (fun n => wN n i) atTop (𝓝 (w i))) →
      (∀ᶠ n in atTop, ∀ i, 0 ≤ wN n i) →
      FiniteLimit (fun n => DirectionalLaws.value (ambientSphere n) (B'.slope n) (L n) (P n) (wN n) ray) v) :
    FiniteLimit (fun n => DirectionalLaws.value (shellLaw (matchedCoupling n)) (B.slope n) (L n) (P n) (wN n) ray) v := by
  have endpt (r : ℕ → ℝ) (h : Tendsto r atTop (𝓝 1)) :=
    sphere (endpointBudget r h B) rfl (fun n j => wN n j/r n)
      (fun j => by simpa only [Pi.div_def,div_one] using (hw j).div h one_ne_zero)
      ((hnw.and (h.eventually (lt_mem_nhds zero_lt_one))).mono fun n hn j => div_nonneg (hn.1 j) hn.2.le)
  have hi := endpt upperRadius endpoint_limits.2.1
  have lo := endpt lowerRadius endpoint_limits.1
  apply Shell.shell_limit_from_endpoints endpoint_limits.2.1 endpoint_limits.1 hi.2 lo.2
  filter_upwards [hi.1,lo.1,endpoint_limits.2.2,B.growth.eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ), hnw] with n hhi hlo hl hb hn hw'
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [EReal.coe_div,EReal.coe_div,EReal.coe_toReal hhi.2 hhi.1,EReal.coe_toReal hlo.2 hlo.1]
  exact matched_sandwich (L n) (P n) (hP n) hl hb (wN n) hw' ray

end
end MuonOutlier.DirectionalShell
