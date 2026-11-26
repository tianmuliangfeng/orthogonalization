import MuonOutlier.SpectralSequence
import MuonOutlier.MatrixBlockObjectiveReduction

/-! Extended-real finite-width gains of the full matrix and the polar ray. -/
namespace MuonOutlier.SpectralMatrixLimit
open MeasureTheory Set Filter SpectralSequence MatrixBlockObjective
open scoped Topology
noncomputable section
variable {J F : Type*} {n : ℕ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def free (μ : Measure (Input (Fin n))) (scale B : ℝ) (L : Layout J n) (P : Fin n → F) : EReal :=
  ⨆ Q : Fin n → F, ((-rectLoss μ scale B (L.level ∘ tag L) P Q : ℝ) : EReal)

def polar (μ : Measure (Input (Fin n))) (scale B : ℝ) (L : Layout J n) (P : Fin n → F) : EReal :=
  ⨆ t : Ici (0:ℝ), ((-rectLoss μ scale B (L.level ∘ tag L) P (fun i => (t:ℝ) • P i) : ℝ) : EReal)

def FiniteLimit (V : ℕ → EReal) (v : ℝ) : Prop :=
  (∀ᶠ n in atTop, V n ≠ ⊥ ∧ V n ≠ ⊤) ∧ Tendsto (fun n => (V n).toReal) atTop (𝓝 v)

theorem finiteLimit_of_eventual_coe {V : ℕ → EReal} {f : ℕ → ℝ} {v : ℝ}
    (h : ∀ᶠ n in atTop, V n = (f n : EReal)) (hf : Tendsto f atTop (𝓝 v)) : FiniteLimit V v := by
  refine ⟨h.mono (fun n hn => hn ▸ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩), hf.congr' ?_⟩
  filter_upwards [h] with n hn
  simp [hn]

theorem coe_supremum {α : Type*} (s : Set α) (hs : s.Nonempty) (f : α → ℝ)
    (hbd : BddAbove (f '' s)) : (⨆ x : s, ((f x : ℝ) : EReal)) = (sSup (f '' s) : ℝ) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbd ⟨x.val, x.property, rfl⟩)
  · by_contra! h
    obtain ⟨c,hl,hr⟩ := EReal.exists_between_coe_real h
    have hc : sSup (f '' s) ≤ c := by
      apply csSup_le (hs.image f)
      rintro _ ⟨x,hx,rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun y : s => ((f y : ℝ) : EReal)) ⟨x,hx⟩).trans hl.le)
    exact (not_lt_of_ge hc) (EReal.coe_lt_coe_iff.mp hr)

end
end MuonOutlier.SpectralMatrixLimit
