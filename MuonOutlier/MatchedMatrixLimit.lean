import MuonOutlier.SpectralMatrixLimit
import MuonOutlier.MatchedMatrixInputs
import MuonOutlier.MatchedMatrixRadius

/-! F.1, H.1, and Theorem 4.1 for the actual unrestricted matrix and
polar-ray suprema under the two constructed input laws. -/
namespace MuonOutlier.MatchedMatrix
open MeasureTheory ProbabilityTheory Set Filter SphereGain MatrixBlockObjective SpectralSequence
  SpectralMatrixLimit ShellMatrix BlockDual GaussianDirection
open scoped Topology BigOperators
noncomputable section

variable {J : Type*} [Fintype J] [Nonempty J]
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

def unrestricted (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (ν : ∀ n, Measure (Pair n)) (n : ℕ) :=
  free (shellLaw (ν n)) 1 (B.slope n) (D.layout n) (P n)

def common (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (ν : ∀ n, Measure (Pair n)) (n : ℕ) :=
  polar (shellLaw (ν n)) 1 (B.slope n) (D.layout n) (P n)

def gap (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (ν : ∀ n, Measure (Pair n)) (n : ℕ) : ℝ :=
  (unrestricted D B P ν n).toReal - (common D B P ν n).toReal

structure ShellConclusion (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (ν : ∀ n, Measure (Pair n)) : Prop where
  free_limit : FiniteLimit (unrestricted D B P ν) (angValue D.theta D.mass B.b)
  polar_limit : FiniteLimit (common D B P ν) 1
  gap_limit : Tendsto (gap D B P ν) atTop (𝓝 (angValue D.theta D.mass B.b - 1))
  gap_zero : Tendsto (gap D B P ν) atTop (𝓝 0) ↔ angularRate D.theta D.mass ≤ B.b

/-- Full asymptotic clause of F.1. The coupling is arbitrary and only the
direction marginal and two deterministic bounds on the radius are assumed. -/
theorem thin_shell (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (hP : ∀ n, Orthonormal ℝ (P n)) (ν : ∀ n, Measure (Pair n)) (lo hi : ℕ → ℝ)
    (hlo : Tendsto lo atTop (𝓝 1)) (hhi : Tendsto hi atTop (𝓝 1))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) ∧ (ν n).map Prod.snd = uniformSphere n ∧
      lo n ≤ hi n ∧ ∀ᵐ w ∂ν n, lo n ≤ w.1 ∧ w.1 ≤ hi n) : ShellConclusion D B P ν := by
  have h := shrinking_from_sphere D.layout P B ν lo hi hlo hhi hν (angValue D.theta D.mass B.b)
    (fun b hb => hb ▸ (sphere_matrix_limit D b P hP).1)
    (fun b _ => (sphere_matrix_limit D b P hP).2.1)
  obtain ⟨u,hu⟩ := (sphere_matrix_limit D B P hP).2.2
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  constructor
  · intro hz
    have he := tendsto_nhds_unique h.2.2 hz
    exact hu.threshold.mp (by linarith)
  · intro hb
    have he : angValue D.theta D.mass B.b - 1 = 0 := by rw [hu.threshold.mpr hb]; ring
    exact he ▸ h.2.2

structure MatchedConclusion (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (vG pG : ℝ) : Prop where
  shell : ShellConclusion D B P matchedCoupling
  gaussian_free : FiniteLimit (unrestricted D B P gaussianCoupling) vG
  gaussian_polar : FiniteLimit (common D B P gaussianCoupling) pG
  gaussian_gap : Tendsto (gap D B P gaussianCoupling) atTop (𝓝 (vG-pG))
  strict : 0 < vG-pG
  zero_budget : B.b=0 → angValue D.theta D.mass B.b = Real.sqrt (dualSq D.mass D.theta) ∧
    vG=Real.sqrt (dualSq D.mass D.theta) ∧ pG=1
  radial_match : ∀ n : ℕ, 0<n →
    (∫ r, r ∂uniformRadialLaw n) = ∫ r, r ∂gaussianRadialLaw n ∧
    variance id (uniformRadialLaw n) = variance id (gaussianRadialLaw n)
  covariance_match : ∀ n : ℕ, 0<n → ∀ i j : Fin n,
    let f (k : Fin n) (p : Pair n) := p.1*coord k p.2
    covariance (f i) (f j) (matchedCoupling n) = (if i=j then (n:ℝ)⁻¹ else 0) ∧
    covariance (f i) (f j) (gaussianCoupling n) = (if i=j then (n:ℝ)⁻¹ else 0)
  atomless_radii : ∀ (m : ℕ) (r : ℝ), uniformRadialLaw (m+1) {r}=0 ∧ gaussianRadialLaw (m+1) {r}=0

private theorem finiteLimit_congr {f g : ℕ → EReal} {v : ℝ} (h : ∀ᶠ n in atTop, f n=g n)
    (hf : FiniteLimit f v) : FiniteLimit g v := by
  refine ⟨?_,hf.2.congr' (h.mono fun n hn => congrArg EReal.toReal hn)⟩
  filter_upwards [h,hf.1] with n hn hfin
  rwa [← hn]

/-- Theorem 4.1 and Corollary H.1. All four suprema use the real laws from
the manuscript. Their eventual finiteness precedes interpreting each gap. -/
theorem matched_matrix_limit (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (hP : ∀ n, Orthonormal ℝ (P n)) (hnonflat : D.mass ≠ D.theta) :
    ∃ vG pG, MatchedConclusion D B P vG pG := by
  have hU := thin_shell D B P hP matchedCoupling lowerRadius upperRadius
    endpoint_limits.1 endpoint_limits.2.1
    ((eventually_gt_atTop (0:ℕ)).mono (fun _ hn => actual_shell_bounds hn))
  obtain ⟨h,u,hdata,hf,hp,_⟩ := gaussian_matrix_limit D B P hP
  have hfree : FiniteLimit (unrestricted D B P gaussianCoupling) (Real.sqrt (dualSq D.mass u)) := by
    apply finiteLimit_congr _ hf
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    cases n with
    | zero => omega
    | succ m => simp only [unrestricted,free, gaussian_coupling_loss]
  have hpol : FiniteLimit (common D B P gaussianCoupling) (Real.sqrt (1/h)) := by
    apply finiteLimit_congr _ hp
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    cases n with
    | zero => omega
    | succ m => simp only [common,polar, gaussian_coupling_loss]
  refine ⟨_,_,⟨hU,hfree,hpol,hfree.2.sub hpol.2,sub_pos.mpr (hdata.strict hnonflat),
    ?_,fun n hn => ⟨(equal_radial_moments hn).1,(equal_radial_moments hn).2.2⟩,
    fun n hn => matched_covariance hn,both_radii_atomless⟩⟩
  intro hb
  obtain ⟨w,hw⟩ := (sphere_matrix_limit D B P hP).2.2
  have hroot := hdata.radial_unique 1 le_rfl (by change radialRate 1 = B.b; simp [radialRate,hb])
  have hu : u=D.theta := hdata.zero_budget hb
  exact ⟨(hw.zero_budget hb) ▸ hw.value,hu ▸ rfl,by rw [← hroot]; norm_num⟩


/-- H.1 stated directly in terms of the two limiting gain gaps. -/
theorem matched_radial_gaps (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (hP : ∀ n, Orthonormal ℝ (P n)) (hnonflat : D.mass ≠ D.theta) :
    (angularRate D.theta D.mass ≤ B.b →
      Tendsto (gap D B P matchedCoupling) atTop (𝓝 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ Tendsto (gap D B P gaussianCoupling) atTop (𝓝 δ)) ∧
    (B.b=0 →
      Tendsto (gap D B P matchedCoupling) atTop (𝓝 (Real.sqrt (dualSq D.mass D.theta)-1)) ∧
      Tendsto (gap D B P gaussianCoupling) atTop (𝓝 (Real.sqrt (dualSq D.mass D.theta)-1))) := by
  obtain ⟨g,p,h⟩ := matched_matrix_limit D B P hP hnonflat
  refine ⟨fun hb => ⟨h.shell.gap_zero.mpr hb, g-p,h.strict,h.gaussian_gap⟩, ?_⟩
  intro hb
  obtain ⟨hu,hg,hp⟩ := h.zero_budget hb
  exact ⟨hu ▸ h.shell.gap_limit,by simpa only [hg,hp] using h.gaussian_gap⟩

end
end MuonOutlier.MatchedMatrix

