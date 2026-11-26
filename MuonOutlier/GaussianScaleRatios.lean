import MuonOutlier.ScaleInterpolation
import MuonOutlier.GaussianRadialMinimum
/-! The scale ratio of the width-limit optimizer at every nonnegative
Gaussian budget, and the matching spherical ratios at the minimizing radius. -/
namespace MuonOutlier.ScaleInterpolation
open Real Filter Set BlockDual LargeBudget GaussianAngular SpectralMatrixLimit
open scoped Topology BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] {θ s : J→ℝ}

def optimalScale (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i) (b : ℝ) (i : J) :=
  s i / (kktRoot θ s (parameter hθ hs b) i * LargeBudget.free hθ hs b)

theorem scale_ratio (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i) {b : ℝ} (hb : 0≤b) (i j : J) :
    optimalScale hθ hs b i/optimalScale hθ hs b j =
      level (parameter hθ hs b) (s i/θ i)/level (parameter hθ hs b) (s j/θ j) := by
  let z := kktRoot θ s (parameter hθ hs b)
  have hz k : 0<z k := (gaussian_min hθ hs hb).1.1 k
  have hf : 0<LargeBudget.free hθ hs b := sqrt_pos.mpr (Finset.sum_pos
    (fun k _ => div_pos (sq_pos_of_pos (hs k)) (hz k)) Finset.univ_nonempty)
  rw [←normalized_level hθ,←normalized_level hθ]
  unfold optimalScale; field_simp [hf.ne',(hs j).ne',(hz i).ne',(hz j).ne']

theorem interpolation (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i) (i j : J)
    (hr : s j/θ j<s i/θ i) :
    let R b := optimalScale hθ hs b i/optimalScale hθ hs b j
    StrictAntiOn R (Ioi 0) ∧ (∀ b,0≤b → 1<R b) ∧
      Tendsto R (𝓝[>] 0) (𝓝 ((s i/θ i)/(s j/θ j))) ∧ Tendsto R atTop (𝓝 1) := by
  let v := s j/θ j; let r := s i/θ i
  let R b := optimalScale hθ hs b i/optimalScale hθ hs b j
  let f α := level α r/level α v
  have hv := div_pos (hs j) (hθ j)
  have hpos := div_pos (hs i) (hθ i)
  have hR {b : ℝ} (hb : 0≤b) : R b=f (parameter hθ hs b) := scale_ratio hθ hs hb i j
  have hmono : StrictAntiOn R (Ioi 0) := by
    intro b hb c hc hbc
    rw [hR hb.le,hR hc.le]
    exact level_ratio_strict hv hr (parameter_spec hθ hs hb).1 (parameter_spec hθ hs hc).1
      (parameter_strict hθ hs hb hc hbc)
  have htop : Tendsto R atTop (𝓝 1) := ((level_ratio_infty hpos hv).comp (parameter_infty hθ hs)).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun b hb => (hR hb).symm)
  have hcont (u : ℝ) : Continuous (fun α => level α u) := by
    unfold level;apply Continuous.div continuous_const (by fun_prop);intro _;positivity
  have hz : ContinuousAt f 0 := (hcont r).continuousAt.div (hcont v).continuousAt (positive hv).ne'
  have h0 : f 0=r/v := by simp [f,level];ring
  have hzero : Tendsto R (𝓝[>] 0) (𝓝 (r/v)) := by
    rw [←h0]
    exact (hz.tendsto.comp (parameter_zero hθ hs)).congr' ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0<b from self_mem_nhdsWithin).mono
      (fun b hb => (hR hb.le).symm))
  refine ⟨hmono,?_,hzero,htop⟩
  intro b hb
  rcases hb.eq_or_lt with hb|hb
  · subst b
    change 1<R 0
    rw [hR le_rfl,show parameter hθ hs 0=0 by simp [parameter],h0]
    exact (one_lt_div hv).mpr hr
  have h1 : 1≤R (b+1) := le_of_tendsto htop ((eventually_gt_atTop (b+1)).mono fun c hc =>
    (hmono (by linarith : 0<b+1) (by linarith : 0<c) hc).le)
  exact h1.trans_lt (hmono hb (by linarith : 0<b+1) (lt_add_one b))

theorem common_ratios (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i) (hθ1 : ∑ i,θ i=1)
    (hs1 : ∑ i,s i=1) {b : ℝ} (hb : 0≤b) :
    let z := kktRoot θ s (parameter hθ hs b)
    let H := ∑ j,z j
    ∀ x, Feasible (angularSet θ (b-radialRate H)) x → gain s x=angValue θ s (b-radialRate H) →
      ∀ i j, x i / x j=optimalScale hθ hs b i/optimalScale hθ hs b j := by
  let z := kktRoot θ s (parameter hθ hs b)
  let H := ∑ j,z j
  let u := fun i => z i / H
  have hm := radial_minimum hθ hs hθ1 hs1 hb
  have hz j : 0<z j := (gaussian_min hθ hs hb).1.1 j
  have hH : 0<H := hm.1
  have hu j : 0<u j := div_pos (hz j) hH
  have hv : 0<dualSq s u := Finset.sum_pos (fun j _=> div_pos (sq_pos_of_pos (hs j)) (hu j)) Finset.univ_nonempty
  change ∀ x, Feasible (angularSet θ (b-radialRate H)) x → gain s x=angValue θ s (b-radialRate H) →
      ∀ i j, x i / x j=optimalScale hθ hs b i/optimalScale hθ hs b j
  intro x hx he i j
  have heq : gain s x=sqrt (dualSq s u) := he.trans hm.2.2.2.1.symm
  have hf := scales_of_equality hu (sqrt_pos.mpr hv) (sq_sqrt hv.le) (hx.2 u hm.2.2.1) heq
  rw [hf i,hf j,scale_ratio hθ hs hb,←normalized_level hθ,←normalized_level hθ]
  change (s i/(z i/H*sqrt (dualSq s u)))/(s j/(z j/H*sqrt (dualSq s u))) = (s i/z i)/(s j/z j)
  field_simp [hH.ne',(sqrt_pos.mpr hv).ne',(hs j).ne',(hz i).ne',(hz j).ne']
end
end MuonOutlier.ScaleInterpolation
