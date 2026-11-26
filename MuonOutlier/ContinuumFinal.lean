import MuonOutlier.ContinuumZeroMatrix
import MuonOutlier.ContinuumZeroGaussianBlocks
import MuonOutlier.ShellMatrix

/-! The shrinking-shell consequence immediately following Theorem I.1. -/
namespace MuonOutlier.ContinuumZero
open MeasureTheory Filter Real Set GridSpectrum DyadicSpectrum SpectralSequence ShellMatrix
open SpectralMatrixLimit SpectralStability SphereGain MatrixBlockObjective
open scoped Topology BigOperators ENNReal
noncomputable section
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

/-- All conclusions of the continuum-spectrum theorem for a nonnegative
limiting profile, including dyadic gain limits and the extended entropy.
The dyadic Gaussian value agrees with the minimum of the block dual
by `gaussBlock_dual`. -/
theorem limiting_spectrum (A : ∀ n, Fin n → ℝ) (hA : ∀ n i,0≤A n i)
    (h1 : ∀ᶠ n in atTop, (∑ i, A n i)/(n:ℝ)=1) {a : ℝ→ℝ} (h2 : MemLp a 2 unitLaw)
    (hn : ∀ᵐ x ∂unitLaw,0≤a x) (hlim : Tendsto (fun n => size (step (A n)-a)) atTop (𝓝 0))
    (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∃ hm : ∫ x, a x ∂unitLaw = 1,
      let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
      let vs := sphereValue a B.b
      let vg := gaussian ha hn hm B.b
      FiniteLimit (widthSphere A B P) vs ∧ FiniteLimit (widthGaussian A B P) vg ∧
      FiniteLimit (fun n => ContinuumPolar.ray (ambientSphere n) 1 (B.slope n) (A n) (P n)) 1 ∧
      FiniteLimit (fun n => ContinuumPolar.ray (ProbabilityTheory.stdGaussian (Input (Fin n)))
        (1/sqrt n) (B.slope n) (A n) (P n)) (LargeBudget.polar B.b) ∧
      Monotone (fun l => angValue (weight l) (mass a l) B.b) ∧
      Tendsto (fun l => angValue (weight l) (mass a l) B.b) atTop (𝓝 vs) ∧
      Monotone (gaussBlock ha hn hm B.b) ∧ Tendsto (gaussBlock ha hn hm B.b) atTop (𝓝 vg) ∧
      (vs = 1 ↔ extendedEntropy a ≤ ENNReal.ofReal B.b) ∧
      (LargeBudget.polar B.b < vg ↔ ¬ ∃ c : ℝ, a =ᵐ[unitLaw] fun _ => c) ∧
      (B.b = 0 → vg = sqrt (∫ x, a x^2 ∂unitLaw)) ∧
      (0 < B.b → ∃! α : ℝ, 0 < α ∧
        (∫ x, BlockDual.radialRate (ContinuumGaussian.profile α (a x)) ∂unitLaw) = B.b ∧
        vg = sqrt (∫ x, a x^2 / ContinuumGaussian.profile α (a x) ∂unitLaw)) := by
  obtain ⟨hm,hs,hg,hsr,hgr⟩ := matrix_limits A hA h1 h2 hn hlim B P hP
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hblocks := gaussBlock_levels h2 hn hm B.nonneg
  refine ⟨hm,hs,hg,hsr,hgr,sphere_free_mono_nonnegative ha hn hm B.nonneg,
    (sphere_level_converges h2 hn hm B.nonneg).1,hblocks.1,hblocks.2,sphere_threshold h2 hn hm B.nonneg,
    gaussian_rigidity h2 hn hm B.nonneg,?_,?_⟩
  · intro he; simp [he,gaussian,size]
  · intro hb
    let q := ContinuumGaussian.multiplier_nonnegative unitLaw ha hn hm hb
    have hq := ContinuumGaussian.multiplier_nonnegative_spec unitLaw ha hn hm hb
    have hqeq : (∫ x, BlockDual.radialRate (ContinuumGaussian.profile (q^2) (a x)) ∂unitLaw)=B.b := by
      simpa only [q,ContinuumGaussian.profile_square,ContinuumGaussian.budget] using hq.2
    refine ⟨q^2,⟨sq_pos_of_pos hq.1,hqeq,by simp only [gaussian,dite_eq_left hb,q]⟩,?_⟩
    rintro α ⟨hα,hbudget,_⟩
    exact (ContinuumGaussian.unique_alpha_nonnegative unitLaw ha hn hm hb).unique
      ⟨hα,hbudget⟩ ⟨sq_pos_of_pos hq.1,hqeq⟩

theorem shrinking_shell (A : ∀ n, Fin n → ℝ) (hA : ∀ n i,0≤A n i)
    (h1 : ∀ᶠ n in atTop, (∑ i, A n i)/(n:ℝ)=1) {a : ℝ→ℝ} (h2 : MemLp a 2 unitLaw)
    (hp : ∀ᵐ x ∂unitLaw,0≤a x) (hlim : Tendsto (fun n => size (step (A n)-a)) atTop (𝓝 0))
    (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n))
    (ν : ∀ n, Measure (Pair n)) (lo hi : ℕ → ℝ)
    (hlo : Tendsto lo atTop (𝓝 1)) (hhi : Tendsto hi atTop (𝓝 1))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) ∧ (ν n).map Prod.snd = uniformSphere n ∧
      lo n ≤ hi n ∧ ∀ᵐ w ∂ν n, lo n ≤ w.1 ∧ w.1 ≤ hi n) :
    FiniteLimit (fun n => matrixValue (shellLaw (ν n)) 1 (B.slope n) (A n) (P n)) (sphereValue a B.b) ∧
    FiniteLimit (fun n => ContinuumPolar.ray (shellLaw (ν n)) 1 (B.slope n) (A n) (P n)) 1 := by
  let L n : Layout (Fin n) n := {singles n with level := fun i => A n i / n, level_nonneg := fun i => div_nonneg (hA n i) (Nat.cast_nonneg _)}
  have hfin := hν.and ((hlo.eventually (lt_mem_nhds zero_lt_one)).and (B.growth.eventually_ge_atTop 0))
  have hs := hfin.mono (fun n hn => by
    have := hn.1.1
    exact finite_sandwich (ν n) hn.1.2.1 (L n) (P n) hn.2.1 hn.1.2.2.1 hn.1.2.2.2 hn.2.2)
  constructor
  · apply transfer_limit B lo hi hlo hhi (fun n s => matrixValue (ambientSphere n) 1 s (A n) (P n))
    · intro b hb
      obtain ⟨_,h⟩ := matrix_limits A hA h1 h2 hp hlim b P hP
      change FiniteLimit (widthSphere A b P) (sphereValue a B.b)
      rw [←hb]
      exact h.1
    · exact hs.mono (fun _ => And.left)
  · apply transfer_limit B lo hi hlo hhi (fun n s => ContinuumPolar.ray (ambientSphere n) 1 s (A n) (P n))
    · intro b _
      obtain ⟨_,h⟩ := matrix_limits A hA h1 h2 hp hlim b P hP
      exact h.2.2.1
    · exact hs.mono (fun _ => And.right)
end
end MuonOutlier.ContinuumZero
