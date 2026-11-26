import MuonOutlier.GridProfiles
import MuonOutlier.DyadicBlockValues

namespace MuonOutlier.GridSpectrum
open Set Filter MeasureTheory Real SpectralSequence SpectralStability DyadicSpectrum
open scoped Topology BigOperators ENNReal
noncomputable section

theorem mean_le_size {f : ℝ→ℝ} (hf : MemLp f 2 unitLaw) : |∫ t, f t ∂unitLaw| ≤ size f := by
  have h1 : MemLp (fun _ : ℝ => (1:ℝ)) 2 unitLaw := memLp_const _
  have h := abs_real_inner_le_norm (hf.toLp f) (h1.toLp _)
  have he : inner ℝ (hf.toLp f) (h1.toLp _) = ∫ t, f t ∂unitLaw := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,h1.coeFn_toLp] with t ht h1t
    simp [ht]
  simpa only [he,←size_eq_norm, size,one_pow,integral_const,probReal_univ,one_smul,sqrt_one,mul_one] using h

theorem normalized_limit (A : ∀ n, Fin n → ℝ) {a : ℝ→ℝ} (ha : MemLp a 2 unitLaw)
    (h1 : ∀ᶠ n in atTop, (∑ i, A n i)/(n:ℝ)=1)
    (hlim : Tendsto (fun n=>size (step (A n)-a)) atTop (𝓝 0)) : ∫ t, a t ∂unitLaw = 1 := by
  have hbound : ∀ᶠ n in atTop, |1-∫ t, a t ∂unitLaw|≤size (step (A n)-a) := by
    filter_upwards [h1] with n hn
    have h := mean_le_size ((step_memLp (A n)).sub ha)
    simp only [Pi.sub_apply] at h
    rw [integral_sub (step_integrable _) (ha.integrable (by norm_num)),step_integral,hn] at h
    exact h
  have hz : |1-∫ t, a t ∂unitLaw|≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))).symm

def approximant (a : ℝ→ℝ) (l : ℕ) (ha : MemLp a 2 unitLaw) (hp : ∀ᵐ t ∂unitLaw,0<a t)
    (hm : ∫ t, a t ∂unitLaw=1) :=
  data (by positivity : 0<2^l) (mass a l) (fun _=>mass_pos (ha.integrable (by norm_num)) hp _)
    ((integral_cells (ha.integrable (by norm_num)) l).symm.trans hm)

def scaled {J : Type*} {n : ℕ} (L : Layout J n) (i : Fin n) : ℝ := (n:ℝ)*L.level (tag L i)

theorem approximant_limit (a : ℝ→ℝ) (l : ℕ) (ha : MemLp a 2 unitLaw) (hp : ∀ᵐ t ∂unitLaw,0<a t)
    (hm : ∫ t, a t ∂unitLaw=1) :
    Tendsto (fun n=>size (step (scaled ((approximant a l ha hp hm).layout n))-average a l)) atTop (𝓝 0) := by
  let M := (2:ℕ)^l
  have hM : 0<M := by dsimp [M]; positivity
  let s := mass a l
  have hs (j) : 0≤s j := (mass_pos (ha.integrable (by norm_num)) hp j).le
  let v := fun (n : ℕ) j => (n:ℝ)*(layout hM s hs n).level j
  have hv j : Tendsto (fun n=>v n j) atTop (𝓝 (meanOn a l j)) := by
    simpa only [M,Nat.cast_pow,Nat.cast_ofNat,s,mass,meanOn] using level_limit hM s hs j
  have H := variable_levels hM v (meanOn a l) hv
  have he : step (meanOn a l) =ᵐ[unitLaw] average a l := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with t ht
    obtain ⟨j,hj⟩ := has_cell hM ht
    have hdy : t∈DyadicSpectrum.cell l j := by
      rw [cell_interval]
      simpa only [GridSpectrum.cell,M,Nat.cast_pow,Nat.cast_ofNat] using hj
    exact (step_on_cell _ hj).trans (average_on_cell (ha.integrable (by norm_num)) hdy).symm
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp H
  rw [sqrt_zero] at hsqrt
  apply hsqrt.congr
  intro n
  simp only [Function.comp_apply,size,Pi.sub_apply]
  apply congrArg sqrt
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [← ht]
  rfl

theorem norm_limit {A : ∀ n, Fin n → ℝ} {a : ℝ→ℝ} (ha : MemLp a 2 unitLaw)
    (hlim : Tendsto (fun n=>size (step (A n)-a)) atTop (𝓝 0)) :
    Tendsto (fun n=>rms (A n)) atTop (𝓝 (size a)) := by
  have ht := tendsto_iff_dist_tendsto_zero.mpr
    (show Tendsto (fun n => dist ((step_memLp (A n)).toLp _) (ha.toLp _)) atTop (𝓝 0) by
      simpa only [dist_eq_norm_sub, ← MemLp.toLp_sub, ← size_eq_norm] using hlim)
  apply (show Tendsto (fun n=>size (step (A n))) atTop (𝓝 (size a)) by
    simpa only [← size_eq_norm] using ht.norm).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [size,step_sq hn,rms]

end
end MuonOutlier.GridSpectrum
