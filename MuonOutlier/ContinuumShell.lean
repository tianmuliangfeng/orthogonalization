import MuonOutlier.ContinuumMatrix
import MuonOutlier.ShellMatrix

/-! The shrinking-shell consequence immediately following Theorem I.1. -/
namespace MuonOutlier.ContinuumMatrix
open MeasureTheory Filter Real Set GridSpectrum DyadicSpectrum SpectralSequence ShellMatrix
open SpectralMatrixLimit SpectralStability SphereGain MatrixBlockObjective
open scoped Topology BigOperators
noncomputable section
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

theorem shrinking_shell (A : ∀ n, Fin n → ℝ) (hA : ∀ n i,0≤A n i)
    (h1 : ∀ᶠ n in atTop, (∑ i, A n i)/(n:ℝ)=1) {a : ℝ→ℝ} (h2 : MemLp a 2 unitLaw)
    (hp : ∀ᵐ x ∂unitLaw,0<a x) (hlim : Tendsto (fun n => size (step (A n)-a)) atTop (𝓝 0))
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
      obtain ⟨hm,h⟩ := limiting_spectrum A hA h1 h2 hp hlim b P hP
      change FiniteLimit (widthSphere A b P) (sphereValue a B.b)
      rw [←hb]
      exact h.sphere_width
    · exact hs.mono (fun _ => And.left)
  · apply transfer_limit B lo hi hlo hhi (fun n s => ContinuumPolar.ray (ambientSphere n) 1 s (A n) (P n))
    · intro b _
      obtain ⟨hm,h⟩ := limiting_spectrum A hA h1 h2 hp hlim b P hP
      exact h.sphere_ray
    · exact hs.mono (fun _ => And.right)
end
end MuonOutlier.ContinuumMatrix
