import MuonOutlier.LargeBudget
/-! The monotone scale interpolation after the uniform-in-budget paragraph
of Appendix G. Derivatives are taken in log multiplier coordinates. -/
namespace MuonOutlier.ScaleInterpolation
open Real Filter Set BlockDual LargeBudget
open scoped Topology BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] {θ s : J→ℝ}

def level (α r : ℝ) := 2*r/(1+sqrt (1+4*α*r^2))

theorem positive {α r : ℝ} (hr : 0<r) : 0<level α r := div_pos (by positivity) (by positivity)

omit [Fintype J] [Nonempty J] in
theorem normalized_level (hθ : ∀ i,0<θ i) (α : ℝ) (i : J) :
    s i/kktRoot θ s α i = level α (s i/θ i) := by
  have he : θ i^2+4*α*s i^2=(θ i)^2*(1+4*α*(s i/θ i)^2) := by field_simp [(hθ i).ne']
  unfold kktRoot level
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq (hθ i).le,←mul_one_add]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

theorem log_derivative {r : ℝ} (hr : 0<r) (x : ℝ) :
    HasDerivAt (fun y => log (level (exp y) r))
       (-1/2 + 1/(2*sqrt (1+4*exp x*r^2))) x := by
  let u := fun y : ℝ => 1+4*exp y*r^2
  have hu : HasDerivAt u (4*exp x*r^2) x := by
    simpa only [u] using (((Real.hasDerivAt_exp x).const_mul 4).mul_const (r^2)).const_add 1
  have hp : 0<u x := by dsimp [u];positivity
  have hd := ((hu.sqrt hp.ne').const_add 1).log (by positivity : (1+sqrt (u x))≠0)
  have hfun : (fun y => log (level (exp y) r)) =
      fun y => log (2*r)-log (1+sqrt (u y)) := by
    funext y;exact Real.log_div (by positivity) (by positivity)
  rw [hfun]
  convert hd.const_sub (log (2*r)) using 1
  dsimp only [u];field_simp [hp.ne',(sqrt_pos.mpr hp).ne',(by positivity : (1+sqrt (u x))≠0)]
  nlinarith [sq_sqrt hp.le]

private theorem ratio_anti_log {r v : ℝ} (hv : 0<v) (hrv : v<r) :
    StrictAnti (fun x => log (level (exp x) r)-log (level (exp x) v)) := by
  have h x := (log_derivative (hv.trans hrv) x).sub (log_derivative hv x)
  apply strictAnti_of_deriv_neg
  intro x
  change deriv ((fun y => log (level (exp y) r)) - fun y => log (level (exp y) v)) x < 0
  rw [(h x).deriv]
  have hsq : 0<1+4*exp x*v^2 := by positivity
  have hlt : 1+4*exp x*v^2 <1+4*exp x*r^2 := by
    nlinarith [mul_lt_mul_of_pos_left ((sq_lt_sq₀ hv.le (hv.trans hrv).le).mpr hrv) (exp_pos x)]
  have h := one_div_lt_one_div_of_lt (mul_pos (by norm_num : (0:ℝ)<2) (sqrt_pos.mpr hsq))
    (mul_lt_mul_of_pos_left (sqrt_lt_sqrt hsq.le hlt) (by norm_num : (0:ℝ)<2))
  linarith

theorem level_ratio_strict {r v : ℝ} (hv : 0<v) (hrv : v<r) :
    StrictAntiOn (fun α => level α r / level α v) (Ioi 0) := by
  intro x hx y hy hxy
  have h := ratio_anti_log hv hrv (log_lt_log hx hxy)
  simp only [exp_log hx,exp_log hy] at h
  rw [←log_div (positive (α:=y) (hv.trans hrv)).ne' (positive hv).ne',
      ←log_div (positive (α:=x) (hv.trans hrv)).ne' (positive hv).ne'] at h
  exact (log_lt_log_iff (div_pos (positive (hv.trans hrv)) (positive hv)) (div_pos (positive (hv.trans hrv)) (positive hv))).mp h

private theorem level_at_infty {r : ℝ} (hr : 0<r) :
    Tendsto (fun α : ℝ => sqrt α*level α r) atTop (𝓝 1) := by
  have hinv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp Real.tendsto_sqrt_atTop
  let f := fun x : ℝ => 2*r/(x+sqrt (x^2+4*r^2))
  have hp : sqrt (4*r^2)=2*r := by
    rw [show 4*r^2=(2*r)^2 by ring,sqrt_sq (by positivity)]
  have hc : ContinuousAt f 0 := by
    apply continuousAt_const.div (continuousAt_id.add (continuous_sqrt.continuousAt.comp
      ((continuousAt_id.pow 2).add_const (4*r^2))))
    simpa [hp] using (mul_ne_zero (by norm_num : (2:ℝ)≠0) hr.ne')
  have hf : f 0=1 := by simp [f,hp,hr.ne']
  rw [←hf]
  apply (hc.tendsto.comp hinv).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with α ha
  have hpα := sqrt_pos.mpr ha
  have he : 1+4*α*r^2 = α*((sqrt α)⁻¹^2+4*r^2) := by
    have hsq := sq_sqrt ha.le
    rw [inv_pow,hsq];field_simp
  change 2*r/((sqrt α)⁻¹+sqrt ((sqrt α)⁻¹^2+4*r^2)) = sqrt α*(2*r/(1+sqrt (1+4*α*r^2)))
  rw [he,sqrt_mul ha.le]
  field_simp [hpα.ne']

theorem level_ratio_infty {r v : ℝ} (hr : 0<r) (hv : 0<v) :
    Tendsto (fun α : ℝ => level α r/level α v) atTop (𝓝 1) := by
  have h := (level_at_infty hr).div (level_at_infty hv) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with α ha
  exact mul_div_mul_left _ _ (sqrt_pos.mpr ha).ne'

theorem parameter_strict (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i) :
    StrictMonoOn (parameter hθ hs) (Ioi 0) := by
  intro x hx y hy hxy
  have h1 := parameter_spec hθ hs hx
  have h2 := parameter_spec hθ hs hy
  exact lt_of_not_ge fun hh => (not_le_of_gt hxy)
    (h2.2 ▸ h1.2 ▸ (kkt_rate_strict hθ hs).monotoneOn h2.1.le h1.1.le hh)

theorem parameter_infty (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i) : Tendsto (parameter hθ hs) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  let x := max 0 C
  have hx : 0≤x := le_max_left _ _
  filter_upwards [eventually_gt_atTop (max 0 (gaussianRate θ (kktRoot θ s x)))] with b hb
  have h := parameter_spec hθ hs ((le_max_left _ _).trans_lt hb)
  have hlt : x<parameter hθ hs b := lt_of_not_ge fun hv =>
    (not_le_of_gt ((le_max_right _ _).trans_lt hb)) (h.2 ▸ (kkt_rate_strict hθ hs).monotoneOn h.1.le hx hv)
  exact (le_max_right 0 C).trans hlt.le

theorem parameter_zero (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i) :
    Tendsto (parameter hθ hs) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc;filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with b hb
    exact hc.trans (parameter_spec hθ hs hb).1
  · intro c hc
    have h0 : gaussianRate θ (kktRoot θ s 0)=0 := by simp [kktRoot_zero hθ,gaussianRate,fun j => (hθ j).ne']
    have hp := (kkt_rate_strict hθ hs) (show (0:ℝ)∈Ici 0 from (le_rfl : (0:ℝ)≤0)) hc.le hc
    change gaussianRate θ (kktRoot θ s 0)<gaussianRate θ (kktRoot θ s c) at hp
    rw [h0] at hp
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),(tendsto_nhdsWithin_of_tendsto_nhds (a:=0) tendsto_id).eventually_lt_const hp] with b hb hb'
    have h := parameter_spec hθ hs hb
    exact lt_of_not_ge fun hh => (not_le_of_gt hb') (h.2 ▸ (kkt_rate_strict hθ hs).monotoneOn hc.le h.1.le hh)

end
end MuonOutlier.ScaleInterpolation
