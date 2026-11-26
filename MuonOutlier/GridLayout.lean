import MuonOutlier.GridSampling
import MuonOutlier.SpectralSequence

/-! Finite block spectra with prescribed limiting masses. The tag of a
grid coordinate is the block containing its left endpoint. -/
namespace MuonOutlier.GridSpectrum
open MeasureTheory Filter Real Set SpectralSequence
open scoped Topology BigOperators ENNReal
noncomputable section
variable {M : ℕ} (hM : 0<M)

def count (n : ℕ) (j : Fin M) := Fintype.card {i : Fin n // group hM i=j}

theorem tag_fraction (j : Fin M) : Tendsto (fun n : ℕ => (count hM n j:ℝ)/n) atTop (𝓝 (1/(M:ℝ))) := by
  classical
  let v := fun k : Fin M => if k=j then (1:ℝ) else 0
  let a := fun n (i : Fin n) => v (group hM i)
  have hsum n : ∑ i, a n i = (count hM n j:ℝ) := by
    simp [a,v,count,Fintype.card_subtype]
  have hh : ∫ t, step v t ∂DyadicSpectrum.unitLaw = 1/(M:ℝ) := by
    simp [step_integral,v]
  have hdom n : ∀ᵐ t ∂DyadicSpectrum.unitLaw, ‖step (a n) t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with t ht
    cases n with
    | zero => simp [step]
    | succ k =>
      obtain ⟨i,hi⟩ := has_cell (Nat.succ_pos k) ht
      simp only [step_on_cell _ hi,a,v]
      split_ifs <;> norm_num
  have ht : ∀ᵐ t ∂DyadicSpectrum.unitLaw, Tendsto (fun n => step (a n) t) atTop (𝓝 (step v t)) :=
    (rounded_ae hM v).mono fun t ht => tendsto_const_nhds.congr' (ht.mono fun _ h=>h.symm)
  have H := tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n=>(step_integrable (a n)).1)
    (integrable_const _) hdom ht
  simpa only [hh,step_integral,hsum] using H

def layout (s : Fin M → ℝ) (hs : ∀ j, 0≤s j) (n : ℕ) : Layout (Fin M) n where
  size := count hM n
  index := (Equiv.sigmaCongrRight (fun j => (Fintype.equivFin {i : Fin n // group hM i=j}).symm)).trans
    (Equiv.sigmaFiberEquiv (group hM))
  level := fun j => s j / (count hM n j:ℝ)
  level_nonneg := fun j => div_nonneg (hs j) (Nat.cast_nonneg _)

theorem layout_tag (s : Fin M → ℝ) (hs : ∀ j, 0≤s j) {n : ℕ} (i : Fin n) :
    tag (layout hM s hs n) i=group hM i := rfl

theorem count_pos : ∀ᶠ n : ℕ in atTop, ∀ j, 0<count hM n j := by
  have hm : (0:ℝ) < 1/(M:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  filter_upwards [eventually_all.mpr (fun j => (tag_fraction hM j).eventually_const_lt hm)] with n hn j
  have h := hn j
  exact Nat.pos_of_ne_zero fun hz => by simp [hz] at h

def data (s : Fin M → ℝ) (hs : ∀ j, 0<s j) (h1 : ∑ j, s j=1) : Data (Fin M) where
  layout := layout hM s (fun j => (hs j).le)
  theta := fun _ => 1/M
  mass := s
  norm_one := by
    filter_upwards [count_pos hM] with n hn
    convert h1 using 1
    apply Finset.sum_congr rfl
    intro j _
    change (count hM n j:ℝ)*(s j/count hM n j)=s j
    field_simp [(Nat.cast_pos.mpr (hn j) : 0<(count hM n j:ℝ)).ne']
  theta_pos := fun _ => one_div_pos.mpr (Nat.cast_pos.mpr hM)
  mass_pos := hs
  fractions := tag_fraction hM
  shares := by
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [count_pos hM] with n hn
    change s j=(count hM n j:ℝ)*(s j/count hM n j)
    field_simp [(Nat.cast_pos.mpr (hn j) : 0<(count hM n j:ℝ)).ne']

/-- The dimension-scaled singular value on every block has its stipulated
limit, including widths off the dyadic subsequences. -/
theorem level_limit (s : Fin M → ℝ) (hs : ∀ j, 0≤s j) (j : Fin M) :
    Tendsto (fun n : ℕ => (n:ℝ)*(layout hM s hs n).level j) atTop (𝓝 ((M:ℝ)*s j)) := by
  have H := (tendsto_const_nhds (x:=s j)).div (tag_fraction hM j)
    (one_div_ne_zero (Nat.cast_pos.mpr hM : (0:ℝ)<M).ne')
  convert H using 1
  · funext n
    change (n:ℝ)*(s j/count hM n j)=s j/((count hM n j:ℝ)/n)
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  · congr 1
    field_simp

end
end MuonOutlier.GridSpectrum
