import MuonOutlier.ContinuumMatrix

/-! Nonnegative limiting profiles, including profiles with a zero set of
positive measure, in the continuum-spectrum theorem. -/
namespace MuonOutlier.ContinuumZero
open MeasureTheory ProbabilityTheory Filter Set Real
open GridSpectrum DyadicSpectrum SpectralSequence SpectralMatrixLimit MatrixBlockObjective
open SpectralStability ContinuumGaussian BlockDual
open scoped Topology BigOperators ENNReal
noncomputable section

/-- The extended integrand uses infinity at zero. The affine term in
`radialRate` integrates to zero for normalized profiles. -/
def extendedRate (x : ℝ) : ℝ≥0∞ := if x ≤ 0 then ∞ else ENNReal.ofReal (radialRate x)

def extendedEntropy (a : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ x, extendedRate (a x) ∂unitLaw

theorem entropy_finite_iff {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hm : ∫ x, a x ∂unitLaw = 1) :
    extendedEntropy a ≠ ∞ ↔ (∀ᵐ x ∂unitLaw, 0 < a x) ∧ Integrable (fun x => log (a x)) unitLaw := by
  have hmR : Measurable extendedRate := by
    unfold extendedRate radialRate
    exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)
  have hEq (hp : ∀ᵐ x ∂unitLaw, 0 < a x) : extendedEntropy a = entropy a :=
    lintegral_congr_ae (hp.mono fun x hx => by simp [extendedRate, not_le.mpr hx])
  constructor
  · intro hf
    have hlt := ae_lt_top' (hmR.comp_aemeasurable ha.aemeasurable) hf
    have hp : ∀ᵐ x ∂unitLaw, 0 < a x := by
      filter_upwards [hlt] with x hx
      by_contra! hz
      change extendedRate (a x) < ∞ at hx
      simp [extendedRate, hz] at hx
    exact ⟨hp, Classical.byContradiction (fun hh => hf ((hEq hp).trans ((entropy_log ha hp hm).2.1.mpr hh)))⟩
  · rintro ⟨hp, hl⟩
    exact fun he => ((entropy_log ha hp hm).2.1.mp ((hEq hp).symm.trans he)) hl

theorem extendedEntropy_log {a : ℝ → ℝ} (ha : Integrable a unitLaw)
    (hp : ∀ᵐ x ∂unitLaw, 0 < a x) (hm : ∫ x, a x ∂unitLaw = 1)
    (hl : Integrable (fun x => log (a x)) unitLaw) :
    extendedEntropy a = ENNReal.ofReal (-(∫ x, log (a x) ∂unitLaw) / 2) := by
  apply Eq.trans _ ((entropy_log ha hp hm).1 hl)
  exact lintegral_congr_ae (hp.mono fun x hx => by simp [extendedRate, not_le.mpr hx])

def mix (t x : ℝ) := (1-t)*x+t

theorem mix_mem {a : ℝ → ℝ} (ha : MemLp a 2 unitLaw) (t : ℝ) :
    MemLp (fun x => mix t (a x)) 2 unitLaw :=
  (ha.const_mul (1-t)).add (memLp_const t)

theorem mix_normalized {a : ℝ → ℝ} (ha : Integrable a unitLaw)
    (hm : ∫ x, a x ∂unitLaw = 1) (t : ℝ) : (∫ x, mix t (a x) ∂unitLaw) = 1 := by
  simp only [mix,integral_add (ha.const_mul _) (integrable_const _),integral_const_mul,
    hm,integral_const,probReal_univ,one_smul]; ring

theorem mix_size (t : ℝ) (a b : ℝ → ℝ) :
    size (fun x => mix t (a x) - mix t (b x)) = |1-t| * size (fun x => a x-b x) := by
  unfold size
  simp only [show ∀ x, (mix t (a x)-mix t (b x))^2=(1-t)^2*((a x-b x)^2) from fun x => by unfold mix;ring,
    integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem mix_distance (t : ℝ) (a : ℝ → ℝ) :
    size (fun x => a x-mix t (a x)) = |t| * size (fun x => a x-1) := by
  unfold size
  simp only [show ∀ x, (a x-mix t (a x))^2=t^2*((a x-1)^2) from fun x => by unfold mix;ring,
    integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem mix_step_limit (A : ∀ n, Fin n → ℝ) {a : ℝ → ℝ} (t : ℝ)
    (hl : Tendsto (fun n => size (step (A n)-a)) atTop (𝓝 0)) :
    Tendsto (fun n => size (step (mix t ∘ A n)-(mix t ∘ a))) atTop (𝓝 0) := by
  have ht := hl.const_mul |1-t|
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change |1-t| * size (fun x => step (A n) x-a x) = _
  rw [←mix_size]
  unfold size
  congr 1
  apply integral_congr_ae
  filter_upwards [step_map_ae hn (A n) (mix t)] with x hx
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [← hx]

variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

/-- Compare unrestricted matrix gains for two profiles with independent
mean-square limits. The finite-width estimate is uniform in their width. -/
theorem matrix_comparison (A D : ∀ n, Fin n → ℝ) (hA : ∀ n i, 0≤A n i)
    (hD : ∀ n i, 0≤D n i) {a d : ℝ → ℝ} (ha : MemLp a 2 unitLaw) (hd : MemLp d 2 unitLaw)
    (hlim : Tendsto (fun n => size (step (A n)-a)) atTop (𝓝 0))
    (hdlim : Tendsto (fun n => size (step (D n)-d)) atTop (𝓝 0))
    (B : Budget) (P : ∀ n,Fin n→F n) (hP : ∀ n,Orthonormal ℝ (P n))
    {v w : ℝ} (hS : FiniteLimit (widthSphere D B P) v) (hG : FiniteLimit (widthGaussian D B P) w) :
    let C := sqrt (2*π)
    let r := size (a-d)
    ((∀ᶠ n in atTop, widthSphere A B P n≠⊥ ∧ widthSphere A B P n≠⊤) ∧
      ∀ ε>0, ∀ᶠ n in atTop, |(widthSphere A B P n).toReal-v|≤C*r+ε) ∧
    ((∀ᶠ n in atTop, widthGaussian A B P n≠⊥ ∧ widthGaussian A B P n≠⊤) ∧
      ∀ ε>0, ∀ᶠ n in atTop, |(widthGaussian A B P n).toReal-w|≤C*r+ε) := by
  let e := fun n => rms (fun i => A n i-D n i)
  have hdist := size_sub_limit ha hd (fun n=>step_memLp (A n)) (fun n=>step_memLp (D n)) hlim hdlim
  have he := hdist.congr' (show ∀ᶠ n in atTop, size (step (A n)-step (D n))=e n by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (step_dist hn _ _).symm)
  have cp : 0<sqrt (2/π) := by positivity
  have gate {g : ℕ→ℝ} {v : ℝ} (hg : Tendsto g atTop (𝓝 v)) :
      ∀ᶠ n in atTop, 2*g n ≤ B.slope n * sqrt (2/π) := by
    filter_upwards [hg.eventually_lt_const (lt_add_one _),
      B.growth.eventually_ge_atTop (2*(v+1)/sqrt (2/π))] with n hn hB
    linarith [(div_le_iff₀ cp).mp hB]
  have both := (eventually_gt_atTop (0:ℕ)).and ((B.growth.eventually_gt_atTop (0:ℝ)).and
    ((gate (norm_limit ha hlim)).and (gate (norm_limit hd hdlim))))
  apply And.intro (bound_near_limit hS he ?_) (bound_near_limit hG he ?_)
  all_goals
    filter_upwards [both] with n h
    obtain ⟨hn,hpos,hAG,hDG⟩ := h
    cases n with
    | zero => omega
    | succ m =>
      have hh := finite_width_stability hpos (A _) (D _) (hA _) (hD _) hAG hDG (P _) (hP _)
      first | exact hh.1 | exact hh.2

end
end MuonOutlier.ContinuumZero
