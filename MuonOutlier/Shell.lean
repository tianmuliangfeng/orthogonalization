import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix F. Continuous linear maps are the updates. The linear functional
`L` is the linear gain (in Euclidean coordinates the Frobenius pairing with
the gradient). Suprema are taken in EReal, including for unbounded gains.
A probability law of directions of unit norm suffices for the comparison. -/

namespace MuonOutlier.Shell

open MeasureTheory Filter
open scoped Topology

variable {Ω X Y : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The positive part of the radial displacement in excess of one. -/
def cost (r d : ℝ) : ℝ := max (r * d - 1) 0

/-- Gain before optimizing, under the joint law of radius and direction. -/
noncomputable def gain (μ : Measure Ω) (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ)
    (ζ : Ω → X) (R : Ω → ℝ) (B : ℝ) (Q : X →L[ℝ] Y) : ℝ :=
  L Q - B * ∫ ω, cost (R ω) ‖Q (ζ ω)‖ ∂μ

/-- The same definition serves for the full update set and the polar ray. -/
noncomputable def value (μ : Measure Ω) (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ)
    (ζ : Ω → X) (C : Set (X →L[ℝ] Y)) (R : Ω → ℝ) (B : ℝ) : EReal :=
  ⨆ q : C, ((gain μ L ζ R B q.val : ℝ) : EReal)

/-- For any nonnegative displacement, increasing the radius increases its cost. -/
theorem cost_mono {r s d : ℝ} (hrs : r ≤ s) (hd : 0 ≤ d) :
    cost r d ≤ cost s d :=
  max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_right hrs hd) _) le_rfl

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ζ : Ω → X}

theorem integrable_cost {R : Ω → ℝ} {h : ℝ}
    (hζ : AEStronglyMeasurable ζ μ) (hunit : ∀ᵐ ω ∂μ, ‖ζ ω‖ = 1)
    (hR : AEStronglyMeasurable R μ) (hRhi : ∀ᵐ ω ∂μ, R ω ≤ h)
    (hh : 0 ≤ h) (Q : X →L[ℝ] Y) :
    Integrable (fun ω => cost (R ω) ‖Q (ζ ω)‖) μ := by
  have hm : AEStronglyMeasurable (fun ω => ‖Q (ζ ω)‖) μ :=
    (Q.continuous.comp_aestronglyMeasurable hζ).norm
  apply (integrable_const (μ := μ) (h * ‖Q‖)).mono'
  · exact ((hR.mul hm).sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  · filter_upwards [hunit, hRhi] with ω hw hr
    have hnorm := Q.le_opNorm (ζ ω)
    rw [hw, mul_one] at hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [mul_le_mul_of_nonneg_right hr (norm_nonneg (Q (ζ ω))),
      mul_le_mul_of_nonneg_left hnorm hh]) (mul_nonneg hh (norm_nonneg _))

theorem value_antitone_radius {R S : Ω → ℝ} {h B : ℝ}
    (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (C : Set (X →L[ℝ] Y))
    (hζ : AEStronglyMeasurable ζ μ) (hunit : ∀ᵐ ω ∂μ, ‖ζ ω‖ = 1)
    (hR : AEStronglyMeasurable R μ) (hS : AEStronglyMeasurable S μ)
    (hrs : ∀ᵐ ω ∂μ, R ω ≤ S ω) (hshi : ∀ᵐ ω ∂μ, S ω ≤ h)
    (hh : 0 ≤ h) (hB : 0 ≤ B) :
    value μ L ζ C S B ≤ value μ L ζ C R B := by
  apply iSup_mono
  intro q
  apply EReal.coe_le_coe_iff.mpr
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hB
  apply integral_mono_ae (integrable_cost hζ hunit hR (by
      filter_upwards [hrs, hshi] with ω h₁ h₂ using h₁.trans h₂) hh q.val)
    (integrable_cost hζ hunit hS hshi hh q.val)
  filter_upwards [hrs] with ω hw
  exact cost_mono hw (norm_nonneg _)

/-- Homogeneity of the linear gain and of the displacement norm, before any supremum. -/
theorem gain_rescale (μ : Measure Ω) (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (ζ : Ω → X)
    {r : ℝ} (hr : 0 < r) (B : ℝ) (Q : X →L[ℝ] Y) :
    gain μ L ζ (fun _ => 1) (r * B) (r • Q) =
      r * gain μ L ζ (fun _ => r) B Q := by
  simp only [gain, cost, map_smul, smul_eq_mul, smul_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr, one_mul]
  ring

/-- Closure holds in particular for all maps and for the nonnegative multiples of a fixed map. -/
def Scales (C : Set (X →L[ℝ] Y)) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ Q ∈ C, r • Q ∈ C

theorem scales_univ : Scales (Set.univ : Set (X →L[ℝ] Y)) :=
  fun _ _ _ _ => Set.mem_univ _

def ray (P : X →L[ℝ] Y) : Set (X →L[ℝ] Y) :=
  {Q | ∃ t : ℝ, 0 ≤ t ∧ Q = t • P}

theorem scales_ray (P : X →L[ℝ] Y) : Scales (ray P) := by
  rintro r hr Q ⟨t, ht, rfl⟩
  exact ⟨r*t, mul_nonneg hr.le ht, (mul_smul r t P).symm⟩

theorem value_at_constant (μ : Measure Ω) (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (ζ : Ω → X)
    (C : Set (X →L[ℝ] Y)) (hC : Scales C) {r : ℝ} (hr : 0 < r) (B : ℝ) :
    value μ L ζ C (fun _ => r) B = value μ L ζ C (fun _ => 1) (r * B) / (r : EReal) := by
  have hp : (0 : EReal) < (r : EReal) := EReal.coe_pos.mpr hr
  apply le_antisymm
  · apply iSup_le
    intro q
    apply (EReal.le_div_iff_mul_le hp (EReal.coe_ne_top r)).mpr
    rw [← EReal.coe_mul, mul_comm, ← gain_rescale μ L ζ hr B q.val]
    exact le_iSup (fun q' : C => ((gain μ L ζ (fun _ => 1) (r * B) q'.val : ℝ) : EReal))
      ⟨r • q.val, hC r hr q.val q.property⟩
  · apply (EReal.div_le_iff_le_mul hp (EReal.coe_ne_top r)).mpr
    apply iSup_le
    intro y
    let q : C := ⟨r⁻¹ • y.val, hC _ (inv_pos.mpr hr) _ y.property⟩
    have hy : r • q.val = y.val := by
      change r • (r⁻¹ • y.val) = y.val
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have h := gain_rescale μ L ζ hr B q.val
    rw [hy] at h
    rw [h, EReal.coe_mul]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact le_iSup (fun q' : C => ((gain μ L ζ (fun _ => r) B q'.val : ℝ) : EReal)) q

/-- The two-radius comparison in Theorem F.1 also holds for infinite suprema. -/
theorem sandwich {R : Ω → ℝ} {lo hi B : ℝ}
    (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (C : Set (X →L[ℝ] Y)) (hC : Scales C)
    (hζ : AEStronglyMeasurable ζ μ) (hunit : ∀ᵐ ω ∂μ, ‖ζ ω‖ = 1)
    (hR : AEStronglyMeasurable R μ) (hl : 0 < lo) (hlh : lo ≤ hi)
    (hlR : ∀ᵐ ω ∂μ, lo ≤ R ω) (hRh : ∀ᵐ ω ∂μ, R ω ≤ hi) (hB : 0 ≤ B) :
    value μ L ζ C (fun _ => 1) (hi * B) / (hi : EReal) ≤ value μ L ζ C R B ∧
    value μ L ζ C R B ≤ value μ L ζ C (fun _ => 1) (lo * B) / (lo : EReal) := by
  have hh := hl.trans_le hlh
  rw [← value_at_constant μ L ζ C hC hh, ← value_at_constant μ L ζ C hC hl]
  exact ⟨value_antitone_radius L C hζ hunit hR aestronglyMeasurable_const hRh
      (Eventually.of_forall fun _ => le_rfl) hh.le hB,
    value_antitone_radius L C hζ hunit aestronglyMeasurable_const hR hlR hRh hh.le hB⟩

/-- Value of a prescribed common step on a unit sphere, with the paper's
nuclear-norm normalization expressed by the linear pairing `L P = 1`. -/
theorem gain_on_ray (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (P : X →L[ℝ] Y)
    (hP : ∀ᵐ ω ∂μ, ‖P (ζ ω)‖ = 1) (hL : L P = 1)
    {t : ℝ} (ht : 0 ≤ t) (B : ℝ) :
    gain μ L ζ (fun _ => 1) B (t • P) = t - B * max (t - 1) 0 := by
  have hi : (∫ ω, cost 1 ‖(t • P) (ζ ω)‖ ∂μ) = max (t - 1) 0 := by
    calc
      _ = ∫ _ : Ω, max (t - 1) 0 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hP] with ω hw
        simp only [cost, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
          hw, mul_one, one_mul]
      _ = _ := by simp
  simp only [gain, map_smul, smul_eq_mul, hL, mul_one, hi]

theorem value_mono_set (μ : Measure Ω) (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (ζ : Ω → X)
    {C D : Set (X →L[ℝ] Y)} (hCD : C ⊆ D) (R : Ω → ℝ) (B : ℝ) :
    value μ L ζ C R B ≤ value μ L ζ D R B := by
  apply iSup_le
  intro q
  exact le_iSup (fun d : D => ((gain μ L ζ R B d.val : ℝ) : EReal))
    ⟨q.val, hCD q.property⟩

theorem sphere_polar_value (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (P : X →L[ℝ] Y)
    (hP : ∀ᵐ ω ∂μ, ‖P (ζ ω)‖ = 1) (hL : L P = 1) {B : ℝ} (hB : 1 ≤ B) :
    value μ L ζ (ray P) (fun _ => 1) B = 1 := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨_, t, ht, rfl⟩
    rw [gain_on_ray L P hP hL ht B]
    apply (EReal.coe_le_coe_iff (y := 1)).mpr
    by_cases hs : t ≤ 1
    · simpa [max_eq_right (sub_nonpos.mpr hs)] using hs
    · have ht1 := le_of_lt (lt_of_not_ge hs)
      rw [max_eq_left (sub_nonneg.mpr ht1)]
      linarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr ht1)]
  · let q : ray P := ⟨1 • P, 1, zero_le_one, rfl⟩
    have h := le_iSup (fun d : ray P => ((gain μ L ζ (fun _ => 1) B d.val : ℝ) : EReal)) q
    change ((gain μ L ζ (fun _ => 1) B (1 • P) : ℝ) : EReal) ≤ _ at h
    rw [gain_on_ray L P hP hL (t := 1) zero_le_one B] at h
    simpa [value] using h

/-- At a small slope both extended suprema equal positive infinity. -/
theorem sphere_unbounded (L : (X →L[ℝ] Y) →ₗ[ℝ] ℝ) (P : X →L[ℝ] Y)
    (hP : ∀ᵐ ω ∂μ, ‖P (ζ ω)‖ = 1) (hL : L P = 1) {B : ℝ} (hB : B < 1) :
    value μ L ζ (ray P) (fun _ => 1) B = ⊤ ∧
    value μ L ζ Set.univ (fun _ => 1) B = ⊤ := by
  have hp : value μ L ζ (ray P) (fun _ => 1) B = ⊤ := by
    apply (EReal.eq_top_iff_forall_lt _).mpr
    intro M
    let t := max 1 ((M - B) / (1 - B) + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht : 0 ≤ t := zero_le_one.trans ht1
    have ha : (M - B) / (1 - B) < t := by
      apply lt_of_lt_of_le _ (le_max_right _ _)
      linarith
    have hb := (div_lt_iff₀ (sub_pos.mpr hB)).mp ha
    let q : ray P := ⟨t • P, t, ht, rfl⟩
    apply lt_of_lt_of_le _ (le_iSup (fun d : ray P =>
      ((gain μ L ζ (fun _ => 1) B d.val : ℝ) : EReal)) q)
    apply EReal.coe_lt_coe_iff.mpr
    change M < gain μ L ζ (fun _ => 1) B (t • P)
    rw [gain_on_ray L P hP hL ht B, max_eq_left (sub_nonneg.mpr ht1)]
    linarith
  refine ⟨hp, top_unique ?_⟩
  rw [← hp]
  exact value_mono_set μ L ζ (Set.subset_univ _) _ _

/-- Limit inference in the last paragraph of the proof of F.1. The two
finite deterministic endpoint gains `Ahi, Alo` come from the sphere theorem,
which is a separate dependency. The inequalities also imply eventual finiteness
of the shell gain before the real limit is taken. -/
theorem shell_limit_from_endpoints {W : ℕ → EReal} {Ahi Alo hi lo : ℕ → ℝ} {v : ℝ}
    (hhi : Tendsto hi atTop (𝓝 1)) (hlo : Tendsto lo atTop (𝓝 1))
    (hAhi : Tendsto Ahi atTop (𝓝 v)) (hAlo : Tendsto Alo atTop (𝓝 v))
    (hs : ∀ᶠ n in atTop,
      ((Ahi n / hi n : ℝ) : EReal) ≤ W n ∧ W n ≤ ((Alo n / lo n : ℝ) : EReal)) :
    (∀ᶠ n in atTop, W n ≠ ⊥ ∧ W n ≠ ⊤) ∧ Tendsto (fun n => (W n).toReal) atTop (𝓝 v) := by
  have hf : ∀ᶠ n in atTop, W n ≠ ⊥ ∧ W n ≠ ⊤ := by
    filter_upwards [hs] with n hn
    exact ⟨(lt_of_lt_of_le (EReal.bot_lt_coe _) hn.1).ne',
      (lt_of_le_of_lt hn.2 (EReal.coe_lt_top _)).ne⟩
  refine ⟨hf, tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => Ahi n / hi n)
    (h := fun n => Alo n / lo n) ?_ ?_ ?_ ?_⟩
  · simpa only [Pi.div_def, div_one] using hAhi.div hhi one_ne_zero
  · simpa only [Pi.div_def, div_one] using hAlo.div hlo one_ne_zero
  · filter_upwards [hs, hf] with n hn hn'
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal hn'.2 hn'.1]
    exact hn.1
  · filter_upwards [hs, hf] with n hn hn'
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal hn'.2 hn'.1]
    exact hn.2

/-- Multiplying a diverging budget by a deterministic radius tending to one
retains both divergence and the exponential rate. -/
theorem rescaled_budget {r B : ℕ → ℝ} {b : ℝ}
    (hr : Tendsto r atTop (𝓝 1)) (hB : Tendsto B atTop atTop)
    (hb : Tendsto (fun n : ℕ => Real.log (B n) / n) atTop (𝓝 b)) :
    Tendsto (fun n => r n * B n) atTop atTop ∧
    Tendsto (fun n : ℕ => Real.log (r n * B n) / n) atTop (𝓝 b) := by
  refine ⟨hr.pos_mul_atTop zero_lt_one hB, ?_⟩
  have hz : Tendsto (fun n : ℕ => Real.log (r n) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Real.log_one, zero_mul] using
      (hr.log one_ne_zero).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hh := hz.add hb
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one), hB.eventually_gt_atTop 0]
    with n hn hn'
  simp only [Real.log_mul (ne_of_gt hn) (ne_of_gt hn'), div_eq_mul_inv, add_mul]

/-- The polar-ray limit of F.1, allowing the input, output and probability
spaces to vary with the width. The hypotheses on the polar map are precisely
the identities used here: unit displacement on unit directions and unit
linear gain. The radius and direction may be dependent. -/
theorem shrinking_shell_polar
    {Ω' X' Y' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
    [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)]
    (μn : ∀ n, Measure (Ω' n)) [∀ n, IsProbabilityMeasure (μn n)]
    (L : ∀ n, (X' n →L[ℝ] Y' n) →ₗ[ℝ] ℝ) (P : ∀ n, X' n →L[ℝ] Y' n)
    (ζn : ∀ n, Ω' n → X' n) (R : ∀ n, Ω' n → ℝ) {hi lo B : ℕ → ℝ}
    (hζ : ∀ n, AEStronglyMeasurable (ζn n) (μn n))
    (hu : ∀ n, ∀ᵐ ω ∂(μn n), ‖ζn n ω‖ = 1)
    (hm : ∀ n, AEStronglyMeasurable (R n) (μn n))
    (hP : ∀ n, ∀ᵐ ω ∂(μn n), ‖P n (ζn n ω)‖ = 1)
    (hL : ∀ n, L n (P n) = 1)
    (hbounds : ∀ᶠ n in atTop, lo n ≤ hi n ∧
      (∀ᵐ ω ∂(μn n), lo n ≤ R n ω) ∧ (∀ᵐ ω ∂(μn n), R n ω ≤ hi n))
    (hhi : Tendsto hi atTop (𝓝 1)) (hlo : Tendsto lo atTop (𝓝 1))
    (hB : Tendsto B atTop atTop) :
    (∀ᶠ n in atTop, value (μn n) (L n) (ζn n) (ray (P n)) (R n) (B n) ≠ ⊥ ∧
      value (μn n) (L n) (ζn n) (ray (P n)) (R n) (B n) ≠ ⊤) ∧
    Tendsto (fun n => (value (μn n) (L n) (ζn n) (ray (P n)) (R n) (B n)).toReal)
      atTop (𝓝 1) := by
  apply shell_limit_from_endpoints (Ahi := fun _ => 1) (Alo := fun _ => 1)
    hhi hlo tendsto_const_nhds tendsto_const_nhds
  have huB := (hhi.pos_mul_atTop zero_lt_one hB).eventually_ge_atTop 1
  have hlB := (hlo.pos_mul_atTop zero_lt_one hB).eventually_ge_atTop 1
  filter_upwards [hbounds, hlo.eventually (lt_mem_nhds zero_lt_one),
    hB.eventually_ge_atTop 0, huB, hlB] with n hb hl hB0 hBhi hBlo
  have h := sandwich (L n) (ray (P n)) (scales_ray _) (hζ n) (hu n) (hm n)
    hl hb.1 hb.2.1 hb.2.2 hB0
  rw [sphere_polar_value (L n) (P n) (hP n) (hL n) hBhi,
    sphere_polar_value (L n) (P n) (hP n) (hL n) hBlo] at h
  simpa only [EReal.coe_div, EReal.coe_one] using h

/-- The sphere input needed from E.1 for the unrestricted clause of F.1.
Both finiteness and convergence are explicit so the total function
`EReal.toReal` is never used as a proxy for finiteness. -/
def SphereLimitAt (F : ℕ → ℝ → EReal) (b v : ℝ) : Prop :=
  ∀ (D : ℕ → ℝ), Tendsto D atTop atTop →
    Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 b) →
    (∀ᶠ n in atTop, F n (D n) ≠ ⊥ ∧ F n (D n) ≠ ⊤) ∧
      Tendsto (fun n => (F n (D n)).toReal) atTop (𝓝 v)

/-- Unrestricted or ray gain on a shrinking shell, conditional on the
corresponding finite sphere optima and sphere limit from E.1. -/
theorem shrinking_shell_of_sphere
    {Ω' X' Y' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
    [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)]
    (μn : ∀ n, Measure (Ω' n)) [∀ n, IsProbabilityMeasure (μn n)]
    (L : ∀ n, (X' n →L[ℝ] Y' n) →ₗ[ℝ] ℝ) (C : ∀ n, Set (X' n →L[ℝ] Y' n))
    (hC : ∀ n, Scales (C n)) (ζn : ∀ n, Ω' n → X' n) (R : ∀ n, Ω' n → ℝ)
    {hi lo B : ℕ → ℝ} {b v : ℝ}
    (hζ : ∀ n, AEStronglyMeasurable (ζn n) (μn n))
    (hu : ∀ n, ∀ᵐ ω ∂(μn n), ‖ζn n ω‖ = 1)
    (hm : ∀ n, AEStronglyMeasurable (R n) (μn n))
    (hbounds : ∀ᶠ n in atTop, lo n ≤ hi n ∧
      (∀ᵐ ω ∂(μn n), lo n ≤ R n ω) ∧ (∀ᵐ ω ∂(μn n), R n ω ≤ hi n))
    (hhi : Tendsto hi atTop (𝓝 1)) (hlo : Tendsto lo atTop (𝓝 1))
    (hB : Tendsto B atTop atTop) (hb : Tendsto (fun n : ℕ => Real.log (B n) / n) atTop (𝓝 b))
    (hsphere : SphereLimitAt (fun n => value (μn n) (L n) (ζn n) (C n) (fun _ => 1)) b v) :
    (∀ᶠ n in atTop, value (μn n) (L n) (ζn n) (C n) (R n) (B n) ≠ ⊥ ∧
      value (μn n) (L n) (ζn n) (C n) (R n) (B n) ≠ ⊤) ∧
    Tendsto (fun n => (value (μn n) (L n) (ζn n) (C n) (R n) (B n)).toReal)
      atTop (𝓝 v) := by
  obtain ⟨hhiB, hhib⟩ := rescaled_budget hhi hB hb
  obtain ⟨hloB, hlob⟩ := rescaled_budget hlo hB hb
  obtain ⟨fh, th⟩ := hsphere _ hhiB hhib
  obtain ⟨fl, tl⟩ := hsphere _ hloB hlob
  apply shell_limit_from_endpoints hhi hlo th tl
  filter_upwards [hbounds, hlo.eventually (lt_mem_nhds zero_lt_one),
    hB.eventually_ge_atTop 0, fh, fl] with n hbounds' hl hB0 hf lf
  have h := sandwich (L n) (C n) (hC n) (hζ n) (hu n) (hm n)
    hl hbounds'.1 hbounds'.2.1 hbounds'.2.2 hB0
  simpa only [EReal.coe_div, EReal.coe_toReal hf.2 hf.1, EReal.coe_toReal lf.2 lf.1] using h

end MuonOutlier.Shell
