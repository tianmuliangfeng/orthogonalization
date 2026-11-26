import MuonOutlier.ModerateUpper

/-! Uniform finite-width parameter bounds and algebra for the moderate-budget error. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real MatchedMatrix SpectralSequence BlockDual
open scoped BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J]

theorem chi_bounds (k : ℕ) (hk : 0 < k) : 1-2/(k:ℝ) ≤ meanRadius k ∧ meanRadius k ≤ 1 := by
  simpa only [meanRadius,RadialMoments.squareVariance_eq_two] using RadialMoments.gaussian_mean_bounds k hk

theorem parameters_uniform {m : ℕ} (L : Layout J (m+1)) {δ : ℝ} (hδ : 0<δ)
    (hθ : ∀j, δ ≤ fraction L j) (hs : ∑ j, share L j = 1) :
    let n := ((m+1:ℕ):ℝ)
    let D := 1+(sqrt δ)⁻¹
    (∀ j, 0<L.size j) ∧ 0 < coefficient L ∧ coefficient L ≤ D ∧
      0 < peak L ∧ peak L ≤ D ∧ (1-2/(δ*n) ≤ minMean L) := by
  let n := ((m+1:ℕ):ℝ)
  have hn : 0<n := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hk j : 0 < L.size j := by
    have h := hδ.trans_le (hθ j)
    change 0 < (L.size j:ℝ)/n at h
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right hn).mp h)
  have hsize j : δ*n ≤ L.size j := (le_div_iff₀ hn).mp (hθ j)
  obtain ⟨hC,hM,_,_,hlin⟩ := trial_parameters L hk hs
  have hC2 : (coefficient L)^2 = dualSq (share L) (fraction L) := 
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hδ.trans_le (hθ j)).le)
  have hsc j : (trialScale L j)^2 * fraction L j ≤ 1 := by
    have h := Finset.single_le_sum (f:=fun j => (share L j)^2/fraction L j)
      (fun j _ => div_nonneg (sq_nonneg _) (hδ.trans_le (hθ j)).le) (Finset.mem_univ j)
    change _ ≤ dualSq (share L) (fraction L) at h
    rw [← hC2,div_le_iff₀ (hδ.trans_le (hθ j))] at h
    unfold trialScale
    rw [div_pow,div_mul_eq_mul_div,div_le_one (sq_pos_of_pos (mul_pos (hδ.trans_le (hθ j)) hC))]
    nlinarith [mul_le_mul_of_nonneg_right h (hδ.trans_le (hθ j)).le]
  have hpeak : peak L ≤ (sqrt δ)⁻¹ := by
    apply Finset.sup'_le
    intro j _
    have h := (mul_le_mul_of_nonneg_left (hθ j) (sq_nonneg (trialScale L j))).trans (hsc j)
    rw [← one_div,le_div_iff₀ (sqrt_pos.mpr hδ)]
    nlinarith [show (trialScale L j*sqrt δ)^2 ≤ 1 by rwa [mul_pow,Real.sq_sqrt hδ.le]]
  have hCpeak : coefficient L ≤ peak L := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
      (show trialScale L (tag L i) ≤ peak L from Finset.le_sup' _ (Finset.mem_univ _))
      (L.level_nonneg (tag L i)))
    have hsum : ∑ i, L.level (tag L i) = 1 := by
      rw [← L.index.sum_comp (fun i => L.level (tag L i)),Fintype.sum_sigma]
      simpa [tag,nsmul_eq_mul,share] using hs
    rw [← Finset.sum_mul, hsum,one_mul] at hh
    exact hlin ▸ hh
  refine ⟨hk,hC,by linarith,hM,by linarith,?_⟩
  apply (Finset.le_inf'_iff _ _).mpr
  intro j _
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (mul_pos hδ hn) (hsize j)
  linarith [(chi_bounds _ (hk j)).1]

/-- Convert both ends of the finite sandwich to an absolute gain error. -/
theorem absolute_error {V : EReal} {C ρ a u D E d err : ℝ} (hC : 0≤C) (hCD : C≤D)
    (hρ : ρ≤1) (ha : 1/2≤a) (hE : 0≤E) (hu : 0≤u) (hD : 0≤D)
    (hρe : 1-ρ≤E*u) (hae : 1-a≤E*u) (hd : 0≤d) (hd' : d≤2*D*u) (herr : err≤2*D*u)
    (hl : (((ρ*C-err)/(1+d):ℝ):EReal) ≤ V) (hh : V ≤ ((C*ρ/a:ℝ):EReal)) :
    |V.toReal-C| ≤ (D*(2*D+2*E+2))*u := by
  have ht : V ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hh
  have hb : V ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hl
  have hlo := EReal.toReal_le_toReal hl (EReal.coe_ne_bot _) ht
  have hhi := EReal.toReal_le_toReal hh hb (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hlo hhi
  have ha0 : 0<a := by linarith
  have hd0 : 0<1+d := by linarith
  have hcρ := mul_le_mul_of_nonneg_left hρ hC
  have hCE (hh : ℝ) (hhe : hh≤E*u) : C*hh ≤ D*(E*u) := 
    (mul_le_mul_of_nonneg_left hhe hC).trans (mul_le_mul_of_nonneg_right hCD (mul_nonneg hE hu))
  have hdc := (mul_le_mul_of_nonneg_left hd' hC).trans (mul_le_mul_of_nonneg_right hCD (by positivity : 0≤2*D*u))
  have hupp : C*ρ/a-C ≤ 2*D*(E*u) := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ ha0).mpr
    have hterm := mul_le_mul_of_nonneg_left ha (show 0≤2*D*(E*u) by positivity)
    nlinarith [hCE _ hae]
  have hlow : C-(ρ*C-err)/(1+d) ≤ D*(2*D+2*E+2)*u := by
    have haux : C-D*(2*D+2*E+2)*u ≤ (ρ*C-err)/(1+d) := by
      apply (le_div_iff₀ hd0).mpr
      have hz := mul_nonneg (show 0 ≤ D*(2*D+2*E+2)*u by positivity) hd
      nlinarith [hCE _ hρe,mul_nonneg hD (mul_nonneg hE hu)]
    linarith
  apply abs_le.mpr
  constructor
  · linarith
  · nlinarith [mul_nonneg (mul_nonneg hD hD) hu, mul_nonneg hD hu]
end
end MuonOutlier.Moderate
