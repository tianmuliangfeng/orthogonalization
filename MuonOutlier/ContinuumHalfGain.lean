import MuonOutlier.ContinuumHalfBlock
import MuonOutlier.ContinuumFinal

namespace MuonOutlier.ContinuumZero
open MeasureTheory Filter Set Real GridSpectrum DyadicSpectrum BlockDual SpectralMatrixLimit
open scoped Topology BigOperators ENNReal
noncomputable section

def halfProfile := step (![2,0] : Fin 2 → ℝ)

private theorem on_two {p : ℝ → Prop} (w : Fin 2 → ℝ) (hp : ∀ i, p (w i)) :
    ∀ᵐ x ∂unitLaw, p (step w x) := by
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with x hx
  obtain ⟨i,hi⟩ := has_cell (by decide : 0<2) hx
  rw [step_on_cell w hi]
  exact hp i

private theorem half_mass (i : Fin 2) :
    mass halfProfile 1 i = (![2,0] : Fin 2 → ℝ) i / 2 := by
  let w : Fin 2 → ℝ := ![2,0]
  have hi : DyadicSpectrum.cell 1 i = GridSpectrum.cell 2 i := by
    rw [DyadicSpectrum.cell_interval]; simp [GridSpectrum.cell]
  unfold mass
  have he : ∀ᵐ x ∂(unitLaw.restrict (DyadicSpectrum.cell 1 i)), halfProfile x=w i := by
    filter_upwards [ae_restrict_mem (μ:=unitLaw) (filtration.le 1 _ (cell_level 1 i))] with x hx
    exact step_on_cell w (hi ▸ hx)
  rw [integral_congr_ae he,setIntegral_const,DyadicSpectrum.cell_mass]
  simp [smul_eq_mul,w,div_eq_inv_mul]

/-- Exact continuum and shrinking-shell limit for an equal-size strong
and weak block. The continuum profile is 2 on the first half and 0
on the second half. -/
theorem half_profile_gain {b : ℝ} (hb : 0≤b) : sphereValue halfProfile b = 1/sqrt (halfCut b) := by
  let t := halfCut b
  obtain ⟨ht,hr⟩ := halfCut_spec hb
  have ht0 : 0<t := lt_of_lt_of_le (by norm_num) ht.1
  have h2 : MemLp halfProfile 2 unitLaw := step_memLp _
  have ha : Integrable halfProfile unitLaw := step_integrable _
  have hn : ∀ᵐ x ∂unitLaw, 0≤halfProfile x := on_two _ (by intro i;fin_cases i <;> norm_num)
  have hm : ∫ x, halfProfile x ∂unitLaw = 1 := by rw [halfProfile,step_integral];norm_num [Fin.sum_univ_two]
  have hs n : ∑ j, mass halfProfile n j = 1 := (integral_cells ha n).symm.trans hm
  let w : Fin 2 → ℝ := ![2*t,2*(1-t)]
  let z := step w
  have hw i : 0<w i := by fin_cases i <;> simp [w] <;> linarith [ht.2]
  have hz := step_integrable w
  have hzp := on_two w hw
  have hzm : ∫ x, z x ∂unitLaw = 1 := by rw [show z = step w from rfl,step_integral];simp [w,Fin.sum_univ_two];ring
  have hlog : Integrable (fun x => log (z x)) unitLaw :=
    (step_integrable (log ∘ w)).congr (step_map_ae (by decide) w log).symm
  have hzE : entropy z ≤ ENNReal.ofReal b := by
    rw [(entropy_log hz hzp hzm).1 hlog,integral_congr_ae (step_map_ae (by decide) w log),step_integral]
    apply ENNReal.ofReal_le_ofReal
    rw [←hr]
    change -((∑ i, (log ∘ w) i) / (2:ℝ))/2 ≤ TwoBlock.rate (1/2) t
    simp only [Fin.sum_univ_two,Function.comp_apply,w,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [log_mul (by norm_num : (2:ℝ)≠0) ht0.ne',log_mul (by norm_num : (2:ℝ)≠0) (sub_pos.mpr ht.2).ne']
    norm_num [TwoBlock.rate,Real.log_div]
    ring_nf
    simp [t]
  have hzK (n : ℕ) : mass z n ∈ angularSet (weight n) b :=
    ⟨fun j => mass_pos hz hzp j,(integral_cells hz n).symm.trans hzm,(ENNReal.ofReal_le_ofReal_iff hb).mp
      ((angular_entropy hz hzp hzm n).trans_le ((entropy_average_le hz hzp n).trans hzE))⟩
  have horder : ∀ᵐ x ∂unitLaw, t*halfProfile x ≤ z x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with x hx
    obtain ⟨i,hi⟩ := has_cell (by decide : 0<2) hx
    change t*step (![2,0] : Fin 2 → ℝ) x ≤ step w x
    rw [step_on_cell _ hi,step_on_cell _ hi]
    fin_cases i <;> simp [w] <;> linarith [ht.2]
  have hle (n : ℕ) (j : Fin (2^n)) : t * mass halfProfile n j ≤ mass z n j := by
    change t * (∫ x in DyadicSpectrum.cell n j, halfProfile x ∂unitLaw) ≤ _
    rw [←integral_const_mul]
    exact integral_mono_ae (ha.integrableOn.const_mul t) hz.integrableOn (ae_restrict_of_ae horder)
  have hupper (n : ℕ) : angValue (weight n) (mass halfProfile n) b ≤ 1 / sqrt t := by
    obtain ⟨u,_,hmin,_,_,hmax,_,_⟩ := angular_optimum_nonnegative (mass_nonneg hn n) (hs n)
      weight_pos (weight_sum n) hb
    unfold angValue
    rw [hmax.csSup_eq]
    apply (hmin.2 ⟨_,hzK n,rfl⟩).trans
    rw [show 1/sqrt t = sqrt (1/t) by simp]
    apply sqrt_le_sqrt
    unfold dualSq
    rw [←(hs n),Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    have hzp' := (hzK n).1 j
    apply (div_le_div_iff₀ hzp' ht0).mpr
    nlinarith [mul_le_mul_of_nonneg_right (hle n j) (mass_nonneg hn n j)]
  have hlim := (sphere_level_converges h2 hn hm hb).1
  have hmono := sphere_free_mono_nonnegative ha hn hm hb
  refine le_antisymm (le_of_tendsto hlim (Eventually.of_forall hupper)) ?_
  apply le_trans _ (hmono.ge_of_tendsto hlim 1)
  obtain ⟨u,hu,_,_,_,hmax,_,_⟩ := angular_optimum_nonnegative (mass_nonneg hn 1) (hs 1)
    weight_pos (weight_sum 1) hb
  unfold angValue
  rw [hmax.csSup_eq]
  have hsum := hu.2.1
  change (∑ i : Fin 2, u i) = 1 at hsum
  rw [Fin.sum_univ_two] at hsum
  have h1 : u 1=1-u 0 := by linarith
  have hu0 : u 0 ∈ Ioo (0:ℝ) 1 := ⟨hu.1 0,by linarith [hu.1 1]⟩
  have hrate : TwoBlock.rate (1/2) (u 0) ≤ b := by
    rw [TwoBlock.rate_eq (by norm_num) hu0]
    rw [show (1:ℝ)-1/2=1/2 by norm_num]
    have hh := hu.2.2
    change (∑ i : Fin 2, weight 1 i*log (weight 1 i/u i)) / 2 ≤ b at hh
    simpa [Fin.sum_univ_two,weight,h1] using hh
  have hval := (half_weak_block hb).1.2 ⟨u 0,⟨hu0,hrate⟩,rfl⟩
  change 1 / sqrt (halfCut b) ≤ sqrt (∑ i : Fin 2, (mass halfProfile 1 i)^2/u i)
  simpa [Fin.sum_univ_two,half_mass,TwoBlock.dual] using hval

/-- The rounded finite-width step profile converges to the exact half
profile whenever the strong and weak levels converge to two and zero.
At even widths the left-endpoint groups both have size n/2. -/
theorem half_grid_limit (v : ℕ → Fin 2 → ℝ)
    (h0 : Tendsto (fun n => v n 0) atTop (𝓝 2))
    (h1 : Tendsto (fun n => v n 1) atTop (𝓝 0)) :
    Tendsto (fun n => size (step (fun i : Fin n => v n (group (by decide : 0<2) i))-halfProfile))
      atTop (𝓝 0) := by
  have hh (j : Fin 2) : Tendsto (fun n => v n j) atTop (𝓝 ((![2,0] : Fin 2→ℝ) j)) := by
    fin_cases j
    · exact h0
    · exact h1
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (variable_levels (by decide : 0<2) v (![2,0] : Fin 2→ℝ) hh)
  rw [sqrt_zero] at h
  exact h.congr fun _ => rfl

/-- The two explicit levels in the example are positive finite-width
perturbations of a normalized, rank-deficient limiting profile. -/
theorem half_grid_perturbation (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => size (step (fun i : Fin n =>
      (![2-δ n,δ n] : Fin 2 → ℝ) (group (by decide : 0<2) i))-halfProfile))
      atTop (𝓝 0) :=
  half_grid_limit _ (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub hδ) hδ

end
end MuonOutlier.ContinuumZero
