import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite variational problems in equations (14)--(15) and (18)--(19).
The deterministic feasible set is represented separately from the random
finite-width gains. All sums are over the fixed finite set of blocks. -/

namespace MuonOutlier.BlockDual

open scoped BigOperators
open Set

variable {ι : Type*} [Fintype ι]

/-- Linear gain for block masses `s` and block update scales `x`. -/
def gain (s x : ι → ℝ) : ℝ := ∑ i, s i * x i

/-- Squared displacement at the block-energy vector `u`. -/
def energy (u x : ι → ℝ) : ℝ := ∑ i, u i * (x i)^2

/-- Square of the proposed dual objective on positive block energies. -/
noncomputable def dualSq (s u : ι → ℝ) : ℝ := ∑ i, s i ^ 2 / u i

/-- Nonnegative block scales satisfying every constraint indexed by `K`. -/
def Feasible (K : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ u ∈ K, energy u x ≤ 1

/-- Completing the square gives the weak-duality bound and its equality condition. -/
theorem residual_identity (s u x : ι → ℝ) (hu : ∀ i, 0 < u i) (v : ℝ) :
    ∑ i, (u i * v * x i - s i)^2 / u i =
      v^2 * energy u x - 2*v * gain s x + dualSq s u := by
  unfold energy gain dualSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(hu i).ne']
  ring

/-- In particular, every feasible gain is at most each positive dual value. -/
theorem weak_duality {s u x : ι → ℝ} {v : ℝ} (hu : ∀ i, 0 < u i)
    (hv : 0 < v) (hv2 : v ^ 2 = dualSq s u) (hx : energy u x ≤ 1) :
    gain s x ≤ v := by
  have hres := residual_identity s u x hu v
  have hpos := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => div_nonneg (sq_nonneg (u i * v * x i - s i)) (hu i).le)
  have hmul := mul_le_mul_of_nonneg_left hx (sq_nonneg v)
  nlinarith

/-- The only way to attain the dual value is to use the optimizer's exact scales. -/
theorem scales_of_equality {s u x : ι → ℝ} {v : ℝ} (hu : ∀ i, 0 < u i)
    (hv : 0 < v) (hv2 : v ^ 2 = dualSq s u) (hx : energy u x ≤ 1)
    (heq : gain s x = v) : ∀ i, x i = s i / (u i * v) := by
  have hres := residual_identity s u x hu v
  have hmul := mul_le_mul_of_nonneg_left hx (sq_nonneg v)
  have hn i := div_nonneg (sq_nonneg (u i * v * x i - s i)) (hu i).le
  have hzero : ∑ i, (u i * v * x i - s i)^2 / u i = 0 := by
    have h0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)
    rw [heq, ← hv2] at hres
    linarith [sq_nonneg v, show 2*v*v = 2*v^2 by ring]
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hzero i (Finset.mem_univ i)
  have hnum : (u i * v * x i - s i)^2 = 0 :=
    (div_eq_zero_iff.mp hi).resolve_right (hu i).ne'
  apply (eq_div_iff (mul_pos (hu i) hv).ne').2
  nlinarith [sq_eq_zero_iff.mp hnum]

/-- A dual point with the first-order support inequality furnishes the maximizer. -/
theorem optimal_scales_of_support {s u : ι → ℝ} {v : ℝ} {K : Set (ι → ℝ)}
    (huK : u ∈ K) (hu : ∀ i, 0 < u i) (hs : ∀ i, 0 ≤ s i)
    (hv : 0 < v) (hv2 : v^2 = dualSq s u)
    (hFO : ∀ z ∈ K, ∑ i, z i * (s i / u i)^2 ≤ dualSq s u) :
    let x := fun i => s i / (u i * v)
    Feasible K x ∧ gain s x = v ∧
      ∀ y, Feasible K y → gain s y ≤ v ∧ (gain s y = v → y = x) := by
  dsimp only
  have hfeas : Feasible K (fun i => s i / (u i * v)) := by
    refine ⟨fun i => div_nonneg (hs i) (mul_pos (hu i) hv).le, ?_⟩
    intro z hz
    have h : energy z (fun i => s i / (u i*v)) =
        (∑ i, z i * (s i/u i)^2) / v^2 := by
      unfold energy
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_inv_rev]
      ring
    rw [h]
    apply (div_le_iff₀ (sq_pos_of_pos hv)).2
    simpa [hv2] using hFO z hz
  have hgain : gain s (fun i => s i / (u i*v)) = v := by
    have h : gain s (fun i => s i / (u i * v)) = dualSq s u / v := by
      unfold gain dualSq
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_inv_rev]
      ring
    rw [h, ← hv2]
    field_simp
  refine ⟨hfeas, hgain, ?_⟩
  intro y hy
  exact ⟨weak_duality hu hv hv2 (hy.2 u huK),
    fun heq => funext (scales_of_equality hu hv hv2 (hy.2 u huK) heq)⟩

/-- For normalized angular energies and masses, the dual is at least one;
the deficit vanishes precisely at the mass vector. -/
theorem simplex_dual_floor {s u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hsum : ∑ i, s i = 1) (husum : ∑ i, u i = 1) :
    1 ≤ dualSq s u ∧ (dualSq s u = 1 ↔ u = s) := by
  have hres := residual_identity s u (fun _ => 1) hu 1
  simp [gain, energy, hsum, husum] at hres
  have hn (i : ι) := div_nonneg (sq_nonneg (u i - s i)) (hu i).le
  have hnn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hz : ∑ i, (u i - s i)^2 / u i = 0 := by linarith
    apply funext
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i (Finset.mem_univ i)
    have hnum := (div_eq_zero_iff.mp hi).resolve_right (hu i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hnum)
  · rintro rfl
    simp at hres
    linarith


/-- At any dual minimizer on a convex positive set, the one-sided difference
quotients along every line segment give the support inequality. -/
theorem support_of_minimum {s u : ι → ℝ} {K : Set (ι → ℝ)}
    (hc : Convex ℝ K) (hpos : ∀ w ∈ K, ∀ i, 0 < w i)
    (hu : u ∈ K) (hmin : IsMinOn (dualSq s) K u) :
    ∀ z ∈ K, ∑ i, z i * (s i / u i)^2 ≤ dualSq s u := by
  intro z hz
  let mix (t : ℝ) := fun i => (1-t)*u i + t*z i
  let q (t : ℝ) := ∑ i, s i^2 * (z i-u i) / (u i * mix t i)
  have hcont : ContinuousAt q 0 := by
    apply tendsto_finsetSum
    intro i _
    apply ContinuousAt.div continuousAt_const
    · exact continuousAt_const.mul
        (((continuousAt_const.sub continuous_id.continuousAt).mul continuousAt_const).add
          (continuous_id.continuousAt.mul continuousAt_const))
    · simpa [mix] using mul_ne_zero (hpos u hu i).ne' (hpos u hu i).ne'
  have hlim : q 0 ≤ 0 := by
    apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) hcont.tendsto)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    have hmix : mix t ∈ K := hc hu hz (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hd : dualSq s u - dualSq s (mix t) = t*q t := by
      unfold dualSq q
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hp := (hpos (mix t) hmix i).ne'
      field_simp [(hpos u hu i).ne', hp]
      dsimp [mix]
      ring
    have hm := (isMinOn_iff.mp hmin) (mix t) hmix
    by_contra! hn
    linarith [mul_pos ht.1 hn]
  have h0 : q 0 = (∑ i, z i * (s i/u i)^2) - dualSq s u := by
    unfold q dualSq
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mix, sub_zero, one_mul, zero_mul, add_zero]
    field_simp [(hpos u hu i).ne']
  linarith

/-- Deterministic max/min identity and uniqueness of the primal optimizer,
for every compact convex energy set contained in the positive orthant.
Both the spherical and Gaussian variational problems use this identity. -/
theorem compact_convex_duality [Nonempty ι] {s : ι → ℝ} {K : Set (ι → ℝ)}
    (hs : ∀ i, 0 < s i) (hcpt : IsCompact K) (hne : K.Nonempty)
    (hc : Convex ℝ K) (hpos : ∀ z ∈ K, ∀ i, 0 < z i) :
    ∃ u ∈ K, let v := Real.sqrt (dualSq s u)
              let x := fun i => s i / (u i * v)
              IsLeast ((fun z => Real.sqrt (dualSq s z)) '' K) v ∧
                Feasible K x ∧ gain s x = v ∧
                IsGreatest (gain s '' {y | Feasible K y}) v ∧
                ∀ y, Feasible K y → gain s y = v → y = x := by
  have hcont : ContinuousOn (dualSq s) K := by
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.div continuousOn_const (continuous_apply i).continuousOn
    exact fun z hz => (hpos z hz i).ne'
  obtain ⟨u, hu, hm⟩ := hcpt.exists_isMinOn hne hcont
  refine ⟨u, hu, ?_⟩
  dsimp only
  have hF : 0 < dualSq s u := Finset.sum_pos
    (fun i _ => div_pos (sq_pos_of_pos (hs i)) (hpos u hu i)) Finset.univ_nonempty
  obtain ⟨hf, hg, ho⟩ := optimal_scales_of_support hu (hpos u hu) (fun i => (hs i).le)
    (Real.sqrt_pos.2 hF) (Real.sq_sqrt hF.le) (support_of_minimum hc hpos hu hm)
  refine ⟨⟨⟨u, hu, rfl⟩, ?_⟩, hf, hg, ⟨⟨_, hf, hg⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Real.sqrt_le_sqrt ((isMinOn_iff.mp hm) z hz)
  · rintro _ ⟨y, hy, rfl⟩
    exact (ho y hy).1
  · exact fun y hy => (ho y hy).2


/-- Spherical rate on the interior of the simplex. Points on the boundary
are excluded by `angularSet`, representing the paper's infinite rate. -/
noncomputable def angularRate (θ u : ι → ℝ) : ℝ :=
  (∑ i, θ i * Real.log (θ i / u i)) / 2

def angularSet (θ : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ (∑ i, u i) = 1 ∧ angularRate θ u ≤ b}

/-- At the angular threshold, the minimum of the squared dual reaches
one precisely when the block mass vector satisfies the rate constraint. -/
theorem angular_threshold {s θ : ι → ℝ} {b : ℝ}
    (hs : ∀ i, 0 < s i) (hsum : ∑ i, s i = 1) :
    IsLeast (dualSq s '' angularSet θ b) 1 ↔ angularRate θ s ≤ b := by
  constructor
  · rintro ⟨⟨u, ⟨hu, husum, hrate⟩, hval⟩, _⟩
    have heq := (simplex_dual_floor hu hsum husum).2.mp hval
    simpa [heq] using hrate
  · intro hb
    refine ⟨⟨s, ⟨hs, hsum, hb⟩, (simplex_dual_floor hs hsum hsum).2.mpr rfl⟩, ?_⟩
    rintro _ ⟨u, ⟨hu, husum, _⟩, rfl⟩
    exact (simplex_dual_floor hu hsum husum).1

/-- Twice the angular rate is a sum of nonnegative coordinate discrepancies.
It vanishes exactly at the typical angular proportions. -/
theorem angularRate_zero_iff {θ u : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hu : ∀ i, 0 < u i)
    (htsum : ∑ i, θ i = 1) (husum : ∑ i, u i = 1) :
    0 ≤ angularRate θ u ∧ (angularRate θ u = 0 ↔ u = θ) := by
  let d := fun i => u i - θ i - θ i * Real.log (u i / θ i)
  have hlog i : Real.log (θ i / u i) = -Real.log (u i / θ i) := by
    rw [Real.log_div (hθ i).ne' (hu i).ne', Real.log_div (hu i).ne' (hθ i).ne']
    ring
  have hid : 2 * angularRate θ u = ∑ i, d i := by
    unfold angularRate d
    simp only [hlog, mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib, husum, htsum]
    ring
  have hcoord i : 0 ≤ d i := by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hu i) (hθ i))) (hθ i).le
    have hid' : θ i * (u i / θ i - 1) = u i - θ i := by field_simp [(hθ i).ne']
    dsimp [d]
    linarith
  have hnn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hcoord i)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hz
    have hsum : ∑ i, d i = 0 := by linarith
    apply funext
    intro i
    have hdi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hcoord j)).mp hsum i (Finset.mem_univ i)
    by_contra ne
    have hr : u i / θ i ≠ 1 := by
      intro hr
      exact ne ((div_eq_one_iff_eq (hθ i).ne').mp hr)
    have h := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos (hu i) (hθ i)) hr) (hθ i)
    have hid' : θ i * (u i / θ i - 1) = u i - θ i := by field_simp [(hθ i).ne']
    dsimp [d] at hdi
    linarith
  · rintro rfl
    simp [angularRate, fun i => (hθ i).ne']

/-- Gaussian energy rate on the positive orthant and its radial contribution. -/
noncomputable def gaussianRate (θ z : ι → ℝ) : ℝ :=
  (∑ i, (z i - θ i - θ i * Real.log (z i / θ i))) / 2

noncomputable def radialRate (h : ℝ) : ℝ := (h - 1 - Real.log h) / 2

/-- At energies `z = h u`, the Gaussian rate is the sum of the radial
rate and the angular rate, as in the proof of Theorem 4.1. -/
theorem gaussian_rate_decomposition {θ u : ι → ℝ} {h : ℝ}
    (hθ : ∀ i, 0 < θ i) (hu : ∀ i, 0 < u i)
    (htsum : ∑ i, θ i = 1) (husum : ∑ i, u i = 1) (hh : 0 < h) :
    gaussianRate θ (fun i => h * u i) = radialRate h + angularRate θ u := by
  have hlog i : Real.log (h * u i / θ i) =
      Real.log h - Real.log (θ i / u i) := by
    rw [Real.log_div (mul_pos hh (hu i)).ne' (hθ i).ne', Real.log_mul hh.ne' (hu i).ne',
      Real.log_div (hθ i).ne' (hu i).ne']
    ring
  unfold gaussianRate radialRate angularRate
  simp only [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    htsum, husum]
  ring

/-- Above unit radius the radial cost increases strictly. -/
theorem radialRate_strict {h k : ℝ} (hh : 1 ≤ h) (hk : h < k) :
    radialRate h < radialRate k := by
  have hh0 : 0 < h := by linarith
  have hk0 : 0 < k := hh0.trans hk
  have hr : 1 < k/h := (one_lt_div hh0).mpr hk
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hk0 hh0) hr.ne'
  rw [Real.log_div hk0.ne' hh0.ne'] at hlog
  have hb : k / h ≤ k - h + 1 := by
    apply (div_le_iff₀ hh0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hh)]
  unfold radialRate
  linarith

/-- Every energy vector below the Gaussian rate budget has radial mass at
most `H`. Equality forces its angular proportions to equal `θ`. -/
theorem gaussian_radial_cap {θ u : ι → ℝ} {h H : ℝ}
    (hθ : ∀ i, 0 < θ i) (hu : ∀ i, 0 < u i)
    (htsum : ∑ i, θ i = 1) (husum : ∑ i, u i = 1) (hh : 0 < h) (hH : 1 ≤ H)
    (hbudget : gaussianRate θ (fun i => h * u i) ≤ radialRate H) :
    h ≤ H ∧ (h = H → u = θ) := by
  rw [gaussian_rate_decomposition hθ hu htsum husum hh] at hbudget
  obtain ⟨hI, hI0⟩ := angularRate_zero_iff hθ hu htsum husum
  constructor
  · by_contra! hlt
    linarith [radialRate_strict hH hlt]
  · rintro rfl
    exact hI0.mp (by linarith)

/-- For nonflat masses the squared dual exceeds the polar squared value
at every feasible Gaussian energy. Applying this at an attained dual
minimum gives the strict deterministic Gaussian gain gap. -/
theorem gaussian_strict_dual {θ s u : ι → ℝ} {h H : ℝ}
    (hθ : ∀ i, 0 < θ i) (hu : ∀ i, 0 < u i)
    (htsum : ∑ i, θ i = 1) (husum : ∑ i, u i = 1) (hssum : ∑ i, s i = 1)
    (hh : 0 < h) (hH : 1 ≤ H) (hne : s ≠ θ)
    (hbudget : gaussianRate θ (fun i => h * u i) ≤ radialRate H) :
    1/H < dualSq s (fun i => h * u i) := by
  obtain ⟨hcap, htyp⟩ := gaussian_radial_cap hθ hu htsum husum hh hH hbudget
  have hH0 : 0 < H := hh.trans_le hcap
  have hid : dualSq s (fun i => h * u i) = dualSq s u / h := by
    unfold dualSq
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_inv_rev]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hid, div_lt_div_iff₀ hH0 hh]
  obtain ⟨hfloor, hfloorEq⟩ := simplex_dual_floor hu hssum husum
  rcases hcap.lt_or_eq with hlt | heq
  · nlinarith [mul_le_mul_of_nonneg_right hfloor hH0.le]
  · have hn : dualSq s u ≠ 1 := by
      intro h1
      exact hne ((hfloorEq.mp h1).symm.trans (htyp heq))
    have hgt := lt_of_le_of_ne hfloor (Ne.symm hn)
    nlinarith [mul_lt_mul_of_pos_right hgt hH0]


/-- Finite rate budgets restrict Gaussian energies to the open positive orthant. -/
def gaussianSet (θ : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ gaussianRate θ z ≤ b}

/-- Each coordinate of a feasible Gaussian energy is separated from zero
and bounded above by constants depending only on the budget and block fraction. -/
theorem gaussian_coordinate_bounds {θ z : ι → ℝ} {b : ℝ}
    (hθ : ∀ i, 0 < θ i) (hz : z ∈ gaussianSet θ b) (i : ι) :
    θ i * Real.exp (-1-2*b/θ i) ≤ z i ∧ z i ≤ 2*(θ i+2*b) := by
  let d := fun j => z j - θ j - θ j * Real.log (z j / θ j)
  have hbudget : (∑ j, d j)/2 ≤ b := hz.2
  have hn j : 0 ≤ d j := by
    have hl := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hz.1 j) (hθ j))) (hθ j).le
    have heq : θ j*(z j/θ j-1) = z j-θ j := by field_simp [(hθ j).ne']
    dsimp [d]; linarith
  have hi := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  have hd : z i - θ i - θ i*Real.log (z i/θ i) ≤ 2*b := by
    change d i ≤ 2*b
    linarith
  have hratio := div_pos (hz.1 i) (hθ i)
  have hscale : θ i*(z i/θ i) = z i := by field_simp [(hθ i).ne']
  constructor
  · have hlog : -1 - 2*b/θ i ≤ Real.log (z i/θ i) := by
      apply le_of_mul_le_mul_left (a := θ i) _ (hθ i)
      have haux : θ i * (-1 - 2*b/θ i) = -θ i - 2*b := by
        field_simp [(hθ i).ne']
      linarith [hz.1 i]
    have hb := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hratio] at hb
    exact (mul_le_mul_of_nonneg_left hb (hθ i).le).trans hscale.le
  · have hl := Real.log_le_sub_one_of_pos (div_pos hratio (by norm_num : (0:ℝ)<2))
    rw [Real.log_div hratio.ne' (by norm_num : (2:ℝ)≠0)] at hl
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hlog : Real.log (z i/θ i) ≤ (z i/θ i)/2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog (hθ i).le]

/-- Closedness follows by restricting the continuous rate to a compact box
with a strictly positive lower corner. -/
theorem gaussianSet_compact {θ : ι → ℝ} {b : ℝ} (hθ : ∀ i, 0 < θ i) :
    IsCompact (gaussianSet θ b) := by
  let lo := fun i => θ i * Real.exp (-1-2*b/θ i)
  let hi := fun i => 2*(θ i+2*b)
  have hl i : 0 < lo i := mul_pos (hθ i) (Real.exp_pos _)
  have hin : gaussianSet θ b ⊆ Icc lo hi := fun _ hz =>
    ⟨fun i => (gaussian_coordinate_bounds hθ hz i).1,
     fun i => (gaussian_coordinate_bounds hθ hz i).2⟩
  have hcont : ContinuousOn (gaussianRate θ) (Icc lo hi) := by
    unfold gaussianRate
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro i _
    have hev := (continuous_apply (A := fun _ : ι => ℝ) i).continuousOn (s := Icc lo hi)
    exact (hev.sub continuousOn_const).sub (continuousOn_const.mul
      ((hev.div_const (θ i)).log (fun z hz => (div_pos ((hl i).trans_le (hz.1 i)) (hθ i)).ne')))
  have heq : gaussianSet θ b = {z | z ∈ Icc lo hi ∧ gaussianRate θ z ≤ b} := by
    ext z
    exact ⟨fun hz => ⟨hin hz, hz.2⟩, fun hz => ⟨fun i => (hl i).trans_le (hz.1.1 i), hz.2⟩⟩
  apply isCompact_Icc.of_isClosed_subset _ hin
  rw [heq]
  exact isClosed_Icc.isClosed_le hcont continuousOn_const

/-- Concavity of log bounds the rate on convex mixtures of positive vectors. -/
theorem gaussianSet_convex {θ : ι → ℝ} {b : ℝ} (hθ : ∀ i, 0 < θ i) :
    Convex ℝ (gaussianSet θ b) := by
  intro z hz w hw α β ha hb hab
  let d := fun (z : ι → ℝ) i => z i - θ i - θ i*Real.log (z i/θ i)
  have hm i : 0 < α*z i+β*w i := (convex_Ioi (𝕜 := ℝ) (0:ℝ)) (x := z i) (hz.1 i) (y := w i) (hw.1 i) ha hb hab
  refine ⟨hm, ?_⟩
  have hterm i : d (α • z + β • w) i ≤ α * d z i + β * d w i := by
    have hl := strictConcaveOn_log_Ioi.concaveOn.2
      (show z i/θ i ∈ Ioi (0:ℝ) from div_pos (hz.1 i) (hθ i))
      (show w i/θ i ∈ Ioi (0:ℝ) from div_pos (hw.1 i) (hθ i)) ha hb hab
    change α * Real.log (z i/θ i) + β * Real.log (w i/θ i) ≤
      Real.log (α * (z i/θ i) + β * (w i/θ i)) at hl
    have hmix : α * (z i/θ i) + β * (w i/θ i) = (α*z i+β*w i)/θ i := by ring
    rw [hmix] at hl
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left hl (hθ i).le, congrArg (fun t => θ i*t) hab]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrz : (∑ i, d z i)/2 ≤ b := hz.2
  have hrw : (∑ i, d w i)/2 ≤ b := hw.2
  change (∑ i, d (α • z + β • w) i)/2 ≤ b
  nlinarith [mul_le_mul_of_nonneg_left hrz ha, mul_le_mul_of_nonneg_left hrw hb,
    congrArg (fun t => t*b) hab]


/-- On the unit-mass hyperplane the Gaussian radial contribution is zero. -/
theorem angularSet_eq_gaussian_slice {θ : ι → ℝ} {b : ℝ}
    (hθ : ∀ i, 0 < θ i) (htsum : ∑ i, θ i = 1) :
    angularSet θ b = gaussianSet θ b ∩ {u | ∑ i, u i = 1} := by
  have hrate u (hu : ∀ i, 0 < u i) (hs : ∑ i, u i = 1) :
      gaussianRate θ u = angularRate θ u := by
    simpa [radialRate] using gaussian_rate_decomposition hθ hu htsum hs (by norm_num : (0:ℝ)<1)
  ext u
  constructor
  · rintro ⟨hu, hsum, hr⟩
    exact ⟨⟨hu, (hrate u hu hsum).trans_le hr⟩, hsum⟩
  · rintro ⟨⟨hu, hr⟩, hsum⟩
    exact ⟨hu, hsum, (hrate u hu hsum).symm.trans_le hr⟩

theorem angularSet_compact_convex {θ : ι → ℝ} {b : ℝ}
    (hθ : ∀ i, 0 < θ i) (htsum : ∑ i, θ i = 1) :
    IsCompact (angularSet θ b) ∧ Convex ℝ (angularSet θ b) := by
  rw [angularSet_eq_gaussian_slice hθ htsum]
  refine ⟨(gaussianSet_compact hθ).inter_right
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const),
    (gaussianSet_convex hθ).inter ?_⟩
  intro u hu w hw a d _ _ had
  change ∑ i, (a * u i + d * w i) = 1
  change (∑ i, u i) = 1 at hu
  change (∑ i, w i) = 1 at hw
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hu, hw] using had

/-- For the actual spherical rate sublevel, the deterministic primal and dual
are attained, the maximizing scales are unique, and the maximum is exactly
one if and only if the budget reaches the angular rate of the block masses. -/
theorem angular_optimum [Nonempty ι] {s θ : ι → ℝ} {b : ℝ}
    (hs : ∀ i, 0 < s i) (hssum : ∑ i, s i = 1)
    (hθ : ∀ i, 0 < θ i) (htsum : ∑ i, θ i = 1) (hb : 0 ≤ b) :
    ∃ u ∈ angularSet θ b, let v := Real.sqrt (dualSq s u)
        let x := fun i => s i / (u i * v)
        IsLeast ((fun w => Real.sqrt (dualSq s w)) '' angularSet θ b) v ∧
          Feasible (angularSet θ b) x ∧ gain s x = v ∧
          IsGreatest (gain s '' {y | Feasible (angularSet θ b) y}) v ∧
          (∀ y, Feasible (angularSet θ b) y → gain s y = v → y = x) ∧
          (v = 1 ↔ angularRate θ s ≤ b) := by
  obtain ⟨hc, hconv⟩ := angularSet_compact_convex (b := b) hθ htsum
  have ht : θ ∈ angularSet θ b :=
    ⟨hθ, htsum, ((angularRate_zero_iff hθ hθ htsum htsum).2.mpr rfl).trans_le hb⟩
  obtain ⟨u, hu, hl, hf, hg, hm, hunique⟩ :=
    compact_convex_duality hs hc ⟨θ, ht⟩ hconv (fun _ hz => hz.1)
  refine ⟨u, hu, hl, hf, hg, hm, hunique, ?_⟩
  have hfloor := simplex_dual_floor hu.1 hssum hu.2.1
  have hpos : 0 ≤ dualSq s u := le_trans zero_le_one hfloor.1
  constructor
  · intro h
    have hsq := Real.sq_sqrt hpos
    rw [h] at hsq
    have heq := hfloor.2.mp (by linarith)
    simpa [heq] using hu.2.2
  · intro hb'
    have hsK : s ∈ angularSet θ b := ⟨hs, hssum, hb'⟩
    have hle := hl.2 (show Real.sqrt (dualSq s s) ∈
        (fun w => Real.sqrt (dualSq s w)) '' angularSet θ b from ⟨s, hsK, rfl⟩)
    rw [(simplex_dual_floor hs hssum hssum).2.mpr rfl, Real.sqrt_one] at hle
    exact le_antisymm hle (by simpa using Real.sqrt_le_sqrt hfloor.1)

/-- The deterministic Gaussian primal has an attained maximum strictly above
the optimal common scale when the spectral mass proportions differ from the
dimension proportions. The radius parameter `H` is `h_b`; equivalently,
the budget in this statement is `radialRate H`. -/
theorem gaussian_optimum_strict [Nonempty ι] {s θ : ι → ℝ} {H : ℝ}
    (hs : ∀ i, 0 < s i) (hssum : ∑ i, s i = 1)
    (hθ : ∀ i, 0 < θ i) (htsum : ∑ i, θ i = 1) (hH : 1 ≤ H) (hne : s ≠ θ) :
    let K := gaussianSet θ (radialRate H)
    ∃ z ∈ K, let v := Real.sqrt (dualSq s z)
              let x := fun i => s i / (z i * v)
              IsLeast ((fun w => Real.sqrt (dualSq s w)) '' K) v ∧
                Feasible K x ∧ gain s x = v ∧ IsGreatest (gain s '' {y | Feasible K y}) v ∧
                (∀ y, Feasible K y → gain s y = v → y = x) ∧ Real.sqrt (1/H) < v := by
  dsimp only
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hb : 0 ≤ radialRate H := by
    unfold radialRate
    linarith [Real.log_le_sub_one_of_pos hH0]
  have ht : θ ∈ gaussianSet θ (radialRate H) := by
    refine ⟨hθ, ?_⟩
    simpa [gaussianRate, fun i => (hθ i).ne'] using hb
  obtain ⟨z, hz, hl, hf, hg, hm, hunique⟩ :=
    compact_convex_duality hs (gaussianSet_compact hθ) ⟨θ, ht⟩
      (gaussianSet_convex hθ) (fun _ hw => hw.1)
  refine ⟨z, hz, hl, hf, hg, hm, hunique, ?_⟩
  let h := ∑ i, z i
  have hh : 0 < h := Finset.sum_pos (fun i _ => hz.1 i) Finset.univ_nonempty
  let u := fun i => z i / h
  have hu i : 0 < u i := div_pos (hz.1 i) hh
  have hun : ∑ i, u i = 1 := by
    simp only [u, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hh.ne'
  have heq : (fun i => h * u i) = z := by
    funext i
    dsimp [u]
    field_simp [hh.ne']
  apply Real.sqrt_lt_sqrt (div_nonneg zero_le_one hH0.le)
  have hr : gaussianRate θ (fun i => h * u i) ≤ radialRate H := heq ▸ hz.2
  simpa [heq] using gaussian_strict_dual hθ hu htsum hun hssum hh hH hne hr


/-- A dual minimizer is unique when all block masses are positive. Equality of
primal scales forces equality of each coordinate of the two dual points. -/
theorem unique_dual_minimizer [Nonempty ι] {s u w : ι → ℝ} {K : Set (ι → ℝ)}
    (hs : ∀ i, 0 < s i) (hc : Convex ℝ K)
    (hpos : ∀ z ∈ K, ∀ i, 0 < z i) (hu : u ∈ K) (hw : w ∈ K)
    (hmu : IsMinOn (dualSq s) K u) (hmw : IsMinOn (dualSq s) K w) : u = w := by
  let v := Real.sqrt (dualSq s u)
  have hF : 0 < dualSq s u := Finset.sum_pos
    (fun i _ => div_pos (sq_pos_of_pos (hs i)) (hpos u hu i)) Finset.univ_nonempty
  have hv : 0 < v := Real.sqrt_pos.mpr hF
  have hvu : v^2 = dualSq s u := Real.sq_sqrt hF.le
  have heq := le_antisymm (isMinOn_iff.mp hmu w hw) (isMinOn_iff.mp hmw u hu)
  obtain ⟨hfu, hgu, _⟩ := optimal_scales_of_support hu (hpos u hu) (fun i => (hs i).le)
    hv hvu (support_of_minimum hc hpos hu hmu)
  have hscale := scales_of_equality (hpos w hw) hv (hvu.trans heq) (hfu.2 w hw) hgu
  funext i
  have h := hscale i
  change s i / (u i * v) = s i / (w i * v) at h
  field_simp [hv.ne', (hpos u hu i).ne', (hpos w hw i).ne'] at h
  nlinarith [hs i]

/-- Below a radial budget, the largest possible Gaussian total energy is `H`,
attained at `H θ`. -/
theorem gaussian_max_energy [Nonempty ι] {θ : ι → ℝ} {H : ℝ}
    (hθ : ∀ i, 0 < θ i) (htsum : ∑ i, θ i = 1) (hH : 1 ≤ H) :
    IsGreatest ((fun z : ι → ℝ => ∑ i, z i) '' gaussianSet θ (radialRate H)) H := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have he : gaussianRate θ (fun i => H * θ i) = radialRate H := by
    rw [gaussian_rate_decomposition hθ hθ htsum htsum hH0,
      (angularRate_zero_iff hθ hθ htsum htsum).2.mpr rfl, add_zero]
  refine ⟨⟨fun i => H * θ i, ⟨fun i => mul_pos hH0 (hθ i), he.le⟩, ?_⟩, ?_⟩
  · change (∑ i, H * θ i) = H
    rw [← Finset.mul_sum, htsum, mul_one]
  · rintro _ ⟨z, hz, rfl⟩
    let h := ∑ i, z i
    have hh : 0 < h := Finset.sum_pos (fun i _ => hz.1 i) Finset.univ_nonempty
    let u := fun i => z i / h
    have hu i : 0 < u i := div_pos (hz.1 i) hh
    have hun : ∑ i, u i = 1 := by
      simp only [u, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hh.ne'
    have heq : (fun i => h * u i) = z := by
      funext i
      dsimp [u]
      field_simp [hh.ne']
    have hr : gaussianRate θ (fun i => h*u i) ≤ radialRate H := heq ▸ hz.2
    exact (gaussian_radial_cap hθ hu htsum hun hh hH hr).1

/-- Exact scalar optimum of the common-step Gaussian variational problem. -/
theorem gaussian_common_optimum [Nonempty ι] {θ : ι → ℝ} {H : ℝ}
    (hθ : ∀ i, 0 < θ i) (htsum : ∑ i, θ i = 1) (hH : 1 ≤ H) :
    IsGreatest {t : ℝ | Feasible (gaussianSet θ (radialRate H)) (fun _ => t)}
      (Real.sqrt (1/H)) := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hsq := Real.sq_sqrt (div_pos zero_lt_one hH0).le
  have hmax := gaussian_max_energy hθ htsum hH
  refine ⟨⟨fun _ => Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · intro z hz
    have hm : (∑ i, z i) ≤ H := hmax.2 ⟨z, hz, rfl⟩
    unfold energy
    rw [← Finset.sum_mul, hsq, one_div, ← div_eq_mul_inv]
    exact (div_le_one hH0).mpr hm
  · intro t ht
    obtain ⟨z, hz, hsum⟩ := hmax.1
    change (∑ i, z i) = H at hsum
    have he := ht.2 z hz
    change (∑ i, z i*t^2) ≤ 1 at he
    rw [← Finset.sum_mul, hsum] at he
    have ht2 : t^2 ≤ 1/H := (le_div_iff₀ hH0).mpr (by linarith)
    nlinarith [Real.sqrt_nonneg (1/H)]

/-- At flat block masses, even the unrestricted deterministic Gaussian optimum
equals the common-step value. -/
theorem gaussian_flat_optimum [Nonempty ι] {θ : ι → ℝ} {H : ℝ}
    (hθ : ∀ i, 0 < θ i) (htsum : ∑ i, θ i = 1) (hH : 1 ≤ H) :
    IsGreatest (gain θ '' {x | Feasible (gaussianSet θ (radialRate H)) x}) (Real.sqrt (1/H)) := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hr : gaussianRate θ (fun i => H * θ i) = radialRate H := by
    rw [gaussian_rate_decomposition hθ hθ htsum htsum hH0,
      (angularRate_zero_iff hθ hθ htsum htsum).2.mpr rfl, add_zero]
  have hK : (fun i => H*θ i) ∈ gaussianSet θ (radialRate H) :=
    ⟨fun i => mul_pos hH0 (hθ i), hr.le⟩
  have hdual : dualSq θ (fun i => H*θ i) = 1/H := by
    unfold dualSq
    have hterm i : θ i^2/(H*θ i) = θ i*H⁻¹ := by field_simp [(hθ i).ne', hH0.ne']
    simp only [hterm, ← Finset.sum_mul, htsum, one_mul, one_div]
  refine ⟨⟨fun _ => Real.sqrt (1/H), (gaussian_common_optimum hθ htsum hH).1, ?_⟩, ?_⟩
  · simp [gain, ← Finset.sum_mul, htsum]
  · rintro _ ⟨x, hx, rfl⟩
    exact weak_duality (fun i => mul_pos hH0 (hθ i))
      (Real.sqrt_pos.mpr (div_pos zero_lt_one hH0))
      ((Real.sq_sqrt (div_nonneg zero_le_one hH0.le)).trans hdual.symm) (hx.2 _ hK)

end MuonOutlier.BlockDual

