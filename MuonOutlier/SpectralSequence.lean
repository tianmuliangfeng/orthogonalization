import MuonOutlier.SpectralBlockLaw
import MuonOutlier.AngularOptimumLimit

/-! The spectral data of E.1 and G.1: a partition of every input
singular frame, its positive singular levels, and limiting masses.
A block may be absent at finitely many widths. -/
namespace MuonOutlier.SpectralSequence
open Set Filter MeasureTheory ProbabilityTheory WithLp BlockDual SpectralBlockLaw
open scoped Topology
noncomputable section

structure Layout (J : Type*) (n : ℕ) where
  size : J → ℕ
  index : (Σ j, Fin (size j)) ≃ Fin n
  level : J → ℝ
  level_nonneg : ∀ j, 0 ≤ level j

variable {J : Type*} [Fintype J]

def tag {n : ℕ} (L : Layout J n) (i : Fin n) := (L.index.symm i).1
def share {n : ℕ} (L : Layout J n) (j : J) : ℝ := (L.size j : ℝ)*L.level j
def fraction {n : ℕ} (L : Layout J n) (j : J) : ℝ := (L.size j : ℝ)/n

theorem sum_size {n : ℕ} (L : Layout J n) : ∑ j, L.size j = n := by
  simpa [Fintype.card_sigma] using Fintype.card_congr L.index

theorem sum_fraction {n : ℕ} (L : Layout J n) (hn : n ≠ 0) : ∑ j, fraction L j = 1 := by
  unfold fraction
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_size]
  exact div_self (Nat.cast_ne_zero.mpr hn)

structure Data (J : Type*) [Fintype J] where
  layout : ∀ n : ℕ, Layout J n
  theta : J → ℝ
  mass : J → ℝ
  norm_one : ∀ᶠ n in atTop, ∑ j, share (layout n) j = 1
  theta_pos : ∀ j, 0 < theta j
  mass_pos : ∀ j, 0 < mass j
  fractions : ∀ j, Tendsto (fun n => fraction (layout n) j) atTop (𝓝 (theta j))
  shares : ∀ j, Tendsto (fun n => share (layout n) j) atTop (𝓝 (mass j))

theorem sum_theta (D : Data J) : ∑ j, D.theta j = 1 := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => D.fractions j)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (sum_fraction _ hn.ne').symm

theorem sum_mass (D : Data J) : ∑ j, D.mass j = 1 := by
  exact tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => D.shares j))
    (tendsto_const_nhds.congr' (D.norm_one.mono fun _ h => h.symm))

theorem eventual_nonempty (D : Data J) : ∀ᶠ n in atTop, ∀ j, 0 < (D.layout n).size j := by
  filter_upwards [eventually_all.mpr (fun j => (D.fractions j).eventually_const_lt (D.theta_pos j))] with n hn j
  by_contra! h
  have := hn j
  simp [fraction,Nat.le_zero.mp h] at this

/-- One budget sequence at finite exponential rate; the same spectral
family can be reused with a rescaled budget in the shell sandwich. -/
structure Budget where
  slope : ℕ → ℝ
  b : ℝ
  nonneg : 0 ≤ b
  growth : Tendsto slope atTop atTop
  rate : Tendsto (fun n : ℕ => Real.log (slope n)/(n:ℝ)) atTop (𝓝 b)

def gauss (D : Data J) (B : Budget) : GaussianOptimum.Regime J where
  q n := fraction (D.layout n)
  sN n := share (D.layout n)
  theta := D.theta
  s := D.mass
  B := B.slope
  p := 1
  b := B.b
  power := le_rfl
  rate_nonneg := B.nonneg
  fractions_pos := D.theta_pos
  masses_pos := D.mass_pos
  masses := D.norm_one.mono fun n hn => ⟨fun j => mul_nonneg (Nat.cast_nonneg _) ((D.layout n).level_nonneg j), hn⟩
  fractions_limit := D.fractions
  masses_limit := D.shares
  budget_growth := B.growth
  budget_rate := B.rate

def sphere (D : Data J) (B : Budget) : AngularOptimum.Regime J where
  toRegime := gauss D B
  total_fractions := sum_theta D

theorem actual_blockLaw {n : ℕ} (L : Layout J n) (hn : n ≠ 0) :
    BlockProbability.blockLaw n (fraction L) (fun _ => (n:ℝ)/2) =
      Measure.pi (fun j => gammaMeasure ((L.size j:ℝ)/2) ((n:ℝ)/2)) := by
  unfold BlockProbability.blockLaw fraction
  congr 1
  funext j
  have h : (n:ℝ) * ((L.size j:ℝ)/n) = (L.size j:ℝ) := by field_simp
  rw [h]

end
end MuonOutlier.SpectralSequence
