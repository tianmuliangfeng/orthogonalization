import MuonOutlier.CompactBudget
import MuonOutlier.SpectralMatrixCorollaries

/-! Uniformity in the Gaussian slope budget on subexponential-to-exponential
windows. An extended-real width gain is eventually finite throughout the window. -/
namespace MuonOutlier.UniformBudget
open Filter Set Real SpectralSequence SpectralMatrixLimit MeasureTheory ProbabilityTheory MatrixBlockObjective
open scoped Topology
noncomputable section

def clamped (L x : ℕ→ℝ) (n : ℕ) := max (L n) (exp ((n:ℝ)*x n))

theorem clamped_rate {L x : ℕ→ℝ} (hL : Tendsto L atTop atTop)
    (hsub : Tendsto (fun n=>log (L n)/(n:ℝ)) atTop (𝓝 0)) {b : ℝ} (hb : 0≤b)
    (hx : Tendsto x atTop (𝓝 b)) :
    Tendsto (clamped L x) atTop atTop ∧ Tendsto (fun n=>log (clamped L x n)/(n:ℝ)) atTop (𝓝 b) := by
  refine ⟨tendsto_atTop_mono (fun _=>le_max_left ..) hL,?_⟩
  have h := hsub.max hx
  rw [max_eq_right hb] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), hL.eventually_gt_atTop 0] with n hn hl
  have hp : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have he : log (clamped L x n)=max (log (L n)) ((n:ℝ)*x n) := by
    unfold clamped
    by_cases hle : L n≤exp ((n:ℝ)*x n)
    · rw [max_eq_right hle,log_exp,max_eq_right ((log_le_iff_le_exp hl).mpr hle)]
    · have hh : (n:ℝ)*x n≤log (L n) := (le_log_iff_exp_le hl).mpr (le_of_not_ge hle)
      rw [max_eq_left (le_of_not_ge hle),max_eq_left hh]
  rw [he,← max_div_div_right hp.le,mul_div_cancel_left₀ _ hp.ne']

theorem window {V : ℕ→ℝ→EReal} {v : ℝ→ℝ}
    (h : ∀ B : Budget, FiniteLimit (fun n=>V n (B.slope n)) (v B.b))
    {C : ℝ} (hC : 0<C) {L : ℕ→ℝ} (hL : Tendsto L atTop atTop)
    (hsub : Tendsto (fun n=>log (L n)/(n:ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, ∀ t∈Icc (L n) (exp ((n:ℝ)*C)), V n t≠⊥ ∧ V n t≠⊤) ∧
    Tendsto (fun n=>sSup ((fun t=>|(V n t).toReal-v (log t/(n:ℝ))|) '' Icc (L n) (exp ((n:ℝ)*C))))
      atTop (𝓝 0) := by
  classical
  let U := fun n r=> V n (max (L n) (exp ((n:ℝ)*r)))
  have lim (x : ℕ→ℝ) (b : ℝ) (hb : b∈Icc 0 C) (ht : Tendsto x atTop (𝓝 b)) :
      FiniteLimit (fun n=>U n (x n)) (v b) := by
    obtain ⟨hg,hr⟩ := clamped_rate hL hsub hb.1 ht
    exact h ⟨clamped L x,b,hb.1,hg,hr⟩
  have herr := CompactBudget.uniform (U:=fun n r=>(U n r).toReal) isCompact_Icc
    (fun x b hb _ ht => (lim x b hb ht).2)
  let e := fun n r => if U n r=⊤ ∨ U n r=⊥ then (1:ℝ) else 0
  have fin := CompactBudget.uniform (U:=e) (f:=fun _=>0) (K:=Icc 0 C) isCompact_Icc
    (fun x b hb _ ht=>tendsto_const_nhds.congr' ((lim x b hb ht).1.mono fun n hn=>by simp [e,hn.1,hn.2]))
  have lookup : ∀ᶠ n in atTop, ∀ t∈Icc (L n) (exp ((n:ℝ)*C)),
      log t/(n:ℝ)∈Icc 0 C ∧ U n (log t/(n:ℝ))=V n t := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hL.eventually_ge_atTop 1] with n hn hl t ht
    have hp : (0:ℝ)<n := Nat.cast_pos.mpr hn
    have ht1 := hl.trans ht.1
    have ht0 : 0<t := zero_lt_one.trans_le ht1
    have hle := (log_le_iff_le_exp ht0).mpr ht.2
    refine ⟨⟨div_nonneg (log_nonneg ht1) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
    simp [U,mul_div_cancel₀ _ hp.ne',exp_log ht0,max_eq_right ht.1]
  have hWin : ∀ᶠ n in atTop, L n≤exp ((n:ℝ)*C) := by
    filter_upwards [hsub.eventually_lt_const hC,hL.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n h hn hn'
    apply (log_le_iff_le_exp hn).mp
    have hh := (div_lt_iff₀ (Nat.cast_pos.mpr hn' : 0<(n:ℝ))).mp h
    linarith
  constructor
  · filter_upwards [lookup,fin 1 zero_lt_one] with n hn he t ht
    obtain ⟨hq,hu⟩ := hn t ht
    have hh := he _ hq
    by_contra! hbad
    simp only [e,hu,sub_zero] at hh
    rcases em (V n t=⊤) with htop|htop
    · simp [htop] at hh
    · have hbot : V n t=⊥ := by by_contra hb;exact htop (hbad hb)
      simp [hbot] at hh
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [lookup,hWin,herr (ε/2) (by linarith)] with n hn hw he
    let s := (fun t=>|(V n t).toReal-v (log t/n)|) '' Icc (L n) (exp ((n:ℝ)*C))
    have hno : s.Nonempty := ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr hw)⟩
    have hbound : ∀ y∈s, y≤ε/2 := by
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨hq,hu⟩ := hn t ht
      simpa only [←hu] using (he _ hq).le
    have hsup := csSup_le hno hbound
    have hnon : 0≤sSup s := by
      obtain ⟨_,ht,heq⟩ := hno.choose_spec
      apply le_trans _ (le_csSup (show BddAbove s from ⟨_,hbound⟩) hno.choose_spec)
      rw [←heq];exact abs_nonneg _
    change dist (sSup s) 0 < ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hnon]
    linarith

theorem gaussian_uniformity {J : Type*} [Fintype J] [Nonempty J] (D : Data J) {F : ℕ→Type*}
    [∀ n, NormedAddCommGroup (F n)] [∀ n,InnerProductSpace ℝ (F n)]
    (P : ∀ n, Fin n→F n) (hP : ∀ n, Orthonormal ℝ (P n))
    {C : ℝ} (hC : 0<C) {L : ℕ→ℝ} (hL : Tendsto L atTop atTop)
    (hsub : Tendsto (fun n=>log (L n)/(n:ℝ)) atTop (𝓝 0)) :
    let U := fun n t=>free (stdGaussian (Input (Fin n))) (1/sqrt n) t (D.layout n) (P n)
    let R := fun n t=>polar (stdGaussian (Input (Fin n))) (1/sqrt n) t (D.layout n) (P n)
    let bound := fun (W : ℕ→ℝ→EReal) (w : ℝ→ℝ) =>
      (∀ᶠ n in atTop, ∀ t∈Icc (L n) (exp ((n:ℝ)*C)), W n t≠⊥ ∧ W n t≠⊤) ∧
      Tendsto (fun n=>sSup ((fun t=>|(W n t).toReal-w (log t/(n:ℝ))|) '' Icc (L n) (exp ((n:ℝ)*C))))
        atTop (𝓝 0)
    bound U (LargeBudget.free D.theta_pos D.mass_pos) ∧ bound R LargeBudget.polar := by
  exact ⟨window (fun B=>((matrix_large_budget_gap D P hP).1 B).1) hC hL hsub,
    window (fun B=>((matrix_large_budget_gap D P hP).1 B).2) hC hL hsub⟩

end
end MuonOutlier.UniformBudget
