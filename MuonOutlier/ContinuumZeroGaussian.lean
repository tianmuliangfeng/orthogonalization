import MuonOutlier.ContinuumZeroSmoothing

namespace MuonOutlier.ContinuumZero
open MeasureTheory Filter Set Real DyadicSpectrum GridSpectrum BlockDual ContinuumGaussian
open scoped Topology BigOperators ENNReal
noncomputable section

def gaussian {a : ℝ→ℝ} (ha : Integrable a unitLaw) (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x)
    (hm : ∫ x, a x ∂unitLaw = 1) (b : ℝ) : ℝ :=
  if hb : 0<b then
    let q := multiplier_nonnegative unitLaw ha hn hm hb
    sqrt (∫ x, (a x)^2/profile (q^2) (a x) ∂unitLaw)
  else size a

theorem gaussian_approx {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw)
    (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x) (hm : ∫ x, a x ∂unitLaw = 1)
    (g : ℕ → ℝ → ℝ) (hg : ∀ k, MemLp (g k) 2 unitLaw)
    (hgn : ∀ k, ∀ᵐ x ∂unitLaw, 0 ≤ g k x) (hgm : ∀ k, ∫ x, g k x ∂unitLaw = 1)
    (hL1 : Tendsto (fun k => ∫ x, |g k x-a x| ∂unitLaw) atTop (𝓝 0))
    (hL2 : Tendsto (fun k => size (g k-a)) atTop (𝓝 0)) (b : ℝ) :
    Tendsto (fun k => gaussian ((hg k).integrable (by norm_num)) (hgn k) (hgm k) b) atTop
      (𝓝 (gaussian (h2.integrable (by norm_num)) hn hm b)) := by
  by_cases hb : 0 < b
  · simp only [gaussian, dite_eq_left hb]
    exact (budget_approximation_nonnegative unitLaw (h2.integrable (by norm_num)) hn hm hb g
      (fun k => (hg k).integrable (by norm_num)) hgn hgm hL1).2
  · simp only [gaussian,dite_eq_right hb]
    have hx := tendsto_iff_dist_tendsto_zero.mpr
      (show Tendsto (fun n => dist ((hg n).toLp _) (h2.toLp a)) atTop (𝓝 0) by
        simpa only [dist_eq_norm_sub, ← MemLp.toLp_sub, ← size_eq_norm] using hL2)
    simpa only [← size_eq_norm] using hx.norm

theorem mix_gaussian_limit {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw)
    (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x) (hm : ∫ x, a x ∂unitLaw = 1) (b : ℝ) :
    let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    Tendsto (fun k => gaussianValue ((mix_mem h2 (fraction k)).integrable (by norm_num))
      (mix_pos hn k) (mix_normalized ha hm (fraction k)) b) atTop (𝓝 (gaussian ha hn hm b)) := by
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  apply gaussian_approx h2 hn hm (fun k => mix (fraction k) ∘ a) (fun k => mix_mem h2 (fraction k))
    (fun k => (mix_pos hn k).mono fun _ h => h.le) (fun k => mix_normalized ha hm (fraction k)) _ _ b
  · have h := fraction_limit.abs.mul_const (∫ x, |1-a x| ∂unitLaw)
    simp only [abs_zero,zero_mul] at h
    apply h.congr
    intro k
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change |fraction k| * |1-a x| = |mix (fraction k) (a x)-a x|
      rw [←abs_mul]
      congr 1; unfold mix; ring
  · have h := fraction_limit.abs.mul_const (size (fun x=>a x-1))
    simp only [abs_zero,zero_mul] at h
    apply h.congr
    intro k
    rw [←mix_distance (fraction k) a]
    unfold size
    congr 1
    exact integral_congr_ae (ae_of_all _ (fun x => sub_sq_comm _ _))

theorem gaussian_rigidity {a : ℝ → ℝ} (h2 : MemLp a 2 unitLaw)
    (hn : ∀ᵐ x ∂unitLaw, 0 ≤ a x) (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0 ≤ b) :
    LargeBudget.polar b < gaussian (h2.integrable (by norm_num)) hn hm b ↔
      ¬ ∃ c : ℝ, a =ᵐ[unitLaw] fun _ => c := by
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have he : (∃ c : ℝ, a =ᵐ[unitLaw] fun _ => c) ↔ a =ᵐ[unitLaw] fun _ => 1 := by
    constructor
    · rintro ⟨c,hc⟩
      have hh : c = 1 := by simpa using (integral_congr_ae hc).symm.trans hm
      simpa only [hh] using hc
    · exact fun h => ⟨1,h⟩
  rw [he]
  rcases hb.eq_or_lt with hb | hb
  · subst b
    have ht : LargeBudget.height 0=1 := (GaussianPhase.radial_root (b:=0) le_rfl).unique
      (LargeBudget.height_spec le_rfl) ⟨le_rfl,by simp [radialRate]⟩
    have h := zero_budget_strict unitLaw ha h2.integrable_sq hm
    simp only [gaussian,lt_irrefl,dite_false,LargeBudget.polar,ht,div_one,sqrt_one,size]
    exact ⟨fun hlt he' => hlt.ne' (h.2.mpr he'),fun hne => lt_of_le_of_ne h.1 (fun he' => hne (h.2.mp he'.symm))⟩
  · have hq := multiplier_nonnegative_spec unitLaw ha hn hm hb
    have hh := LargeBudget.height_spec hb.le
    have h := positive_budget_strict_nonnegative unitLaw ha hn hm hq.1 hq.2 hh.1 hh.2
    simp only [gaussian,dite_eq_left hb,profile_square,LargeBudget.polar]
    exact ⟨fun hlt he' => hlt.ne (h.2.mpr he'),fun hne => lt_of_le_of_ne h.1 (fun he' => hne (h.2.mp he'))⟩

end
end MuonOutlier.ContinuumZero
