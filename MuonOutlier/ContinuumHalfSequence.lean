import MuonOutlier.ContinuumHalfGain

namespace MuonOutlier.ContinuumZero
open MeasureTheory ProbabilityTheory Filter Set Real GridSpectrum DyadicSpectrum
open MatrixBlockObjective SpectralSequence SpectralMatrixLimit ShellMatrix SphereGain
open scoped Topology BigOperators ENNReal
noncomputable section

def weakGrid (δ : ℕ → ℝ) (n : ℕ) (i : Fin n) := (![2-δ n,δ n] : Fin 2→ℝ) (group (by decide : 0<2) i)
def weakMean (δ : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i,weakGrid δ n i)/n
def weakNormalized (δ : ℕ → ℝ) (n : ℕ) (i : Fin n) := weakGrid δ n i / weakMean δ n

/-- At even widths the normalization factor is exactly one. -/
theorem weakMean_even (δ : ℕ → ℝ) (k : ℕ) (hk : 0<k) : weakMean δ (k+k)=1 := by
  have hkp : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have hp : (0:ℝ)<(k+k:ℕ) := by positivity
  have hp' : 0<(k:ℝ)+k := by positivity
  have leftHalf (i : Fin k) : group (by decide : 0<2) (Fin.castAdd k i) = 0 := by
    apply eval_unique (group_mem _ _)
    simp only [left,GridSpectrum.cell,mem_Ico,Fin.val_castAdd,Fin.val_zero,Nat.cast_zero,Nat.cast_add,Nat.cast_ofNat,zero_add,zero_div]
    constructor
    · exact div_nonneg (Nat.cast_nonneg i.val) hp'.le
    · apply (div_lt_iff₀ hp').mpr
      linarith [(Nat.cast_lt.mpr i.isLt : (i.val:ℝ)<k)]
  have rightHalf (i : Fin k) : group (by decide : 0<2) (Fin.natAdd k i)=1 := by
    apply eval_unique (group_mem _ _)
    simp only [left,GridSpectrum.cell,mem_Ico,Fin.val_natAdd,Fin.val_one,Nat.cast_one,Nat.cast_add,Nat.cast_ofNat]
    constructor
    · apply (le_div_iff₀ hp').mpr
      linarith [Nat.cast_nonneg (α:=ℝ) i.val]
    · apply (div_lt_iff₀ hp').mpr
      linarith [(Nat.cast_lt.mpr i.isLt : (i.val:ℝ)<k)]
  unfold weakMean
  rw [Fin.sum_univ_add]
  simp only [weakGrid,leftHalf,rightHalf,Matrix.cons_val_zero,Matrix.cons_val_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (div_eq_one_iff_eq hp.ne').mpr
  push_cast;ring

variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

/-- The original even-width sequence is embedded in a mean-one sequence at
every width. At odd widths dividing by the empirical mean is immaterial
to the limit. The returned sphere and shell limits are the unrestricted
and polar-ray gains of the matrix objective. -/
theorem half_weak_sphere_shell (δ : ℕ → ℝ) (hδ : ∀ n, δ n ∈ Ioo (0:ℝ) 1)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (B : Budget) (P : ∀ n, Fin n → F n)
    (hP : ∀ n, Orthonormal ℝ (P n)) (ν : ∀ n, Measure (Pair n)) (lo hi : ℕ → ℝ)
    (hlo : Tendsto lo atTop (𝓝 1)) (hhi : Tendsto hi atTop (𝓝 1))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) ∧ (ν n).map Prod.snd = uniformSphere n ∧
      lo n ≤ hi n ∧ ∀ᵐ w ∂ν n, lo n ≤ w.1 ∧ w.1 ≤ hi n) :
    let A := weakNormalized δ
    let V := 1/sqrt (halfCut B.b)
    (∀ k, 0<k → A (k+k)=weakGrid δ (k+k)) ∧
    FiniteLimit (widthSphere A B P) V ∧
    FiniteLimit (fun n => ContinuumPolar.ray (ambientSphere n) 1 (B.slope n) (A n) (P n)) 1 ∧
    FiniteLimit (fun n => SpectralStability.matrixValue (shellLaw (ν n)) 1 (B.slope n) (A n) (P n)) V ∧
    FiniteLimit (fun n => ContinuumPolar.ray (shellLaw (ν n)) 1 (B.slope n) (A n) (P n)) 1 ∧ 0<V-1 := by
  have h2 : MemLp halfProfile 2 unitLaw := step_memLp _
  have hn : ∀ᵐ x ∂unitLaw, 0≤halfProfile x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with x hx
    obtain ⟨i,hi⟩ := has_cell (by decide : 0<2) hx
    rw [halfProfile,step_on_cell _ hi];fin_cases i <;> norm_num
  have hm : ∫ x, halfProfile x ∂unitLaw = 1 := by rw [halfProfile,step_integral];norm_num [Fin.sum_univ_two]
  have hraw (n) (i : Fin n) : 0 < weakGrid δ n i := by
    unfold weakGrid; generalize group (by decide : 0<2) i=j
    fin_cases j <;> simp <;> linarith [(hδ n).1,(hδ n).2]
  have hmean : Tendsto (weakMean δ) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ (half_grid_perturbation δ hδ0)
    intro n
    have h := mean_le_size ((step_memLp (weakGrid δ n)).sub h2)
    simp only [Pi.sub_apply] at h
    rw [integral_sub (step_integrable _) (h2.integrable (by norm_num)),hm,step_integral] at h
    exact h
  have hmpos (n : ℕ) : 0 ≤ weakMean δ n :=
    div_nonneg (Finset.sum_nonneg fun i _ => (hraw n i).le) (Nat.cast_nonneg _)
  have hA (n i) : 0≤weakNormalized δ n i := div_nonneg (hraw n i).le (hmpos n)
  have hnorm : ∀ᶠ n in atTop, (∑ i,weakNormalized δ n i)/(n:ℝ)=1 := by
    filter_upwards [hmean.eventually_const_lt zero_lt_one] with n hpos
    simp only [weakNormalized,←Finset.sum_div]
    change (∑ i, weakGrid δ n i)/weakMean δ n/n=1
    rw [div_right_comm,←weakMean,div_self hpos.ne']
  let v n (j : Fin 2) := ((![2-δ n,δ n] : Fin 2 → ℝ) j)/weakMean δ n
  have h0 : Tendsto (fun n=>v n 0) atTop (𝓝 2) := by
    simpa [v,Pi.div_def] using ((tendsto_const_nhds (x:=(2:ℝ))).sub hδ0).div hmean one_ne_zero
  have h1 : Tendsto (fun n=>v n 1) atTop (𝓝 0) := by
    simpa [v,Pi.div_def] using hδ0.div hmean one_ne_zero
  have hlim := half_grid_limit v h0 h1
  obtain ⟨_,hs,_,hr,_⟩ := matrix_limits (weakNormalized δ) hA hnorm h2 hn hlim B P hP
  obtain ⟨hsh,hshr⟩ := shrinking_shell (weakNormalized δ) hA hnorm h2 hn hlim B P hP ν lo hi hlo hhi hν
  rw [half_profile_gain B.nonneg] at hs hsh
  exact ⟨fun k hk => by funext i;simp [weakNormalized,weakMean_even δ k hk],hs,hr,hsh,hshr,(half_weak_block B.nonneg).2⟩

end
end MuonOutlier.ContinuumZero
