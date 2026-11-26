import MuonOutlier.TwoLevelCorrection
import MuonOutlier.SpechtNumerics
import MuonOutlier.CriticalRightSlope

/-! The equal-block 2:1 example at the *exact* exponential budget in §4. -/
namespace MuonOutlier.BetaMatrix
open Set Real Filter Matrix Moments SphereGain SphereRotation BetaTail Asymptotics
open scoped Topology ENNReal NNReal
noncomputable section

/-- Two upper/lower blocks of equal width have a subcritical budget at the
limiting transition.  Both asymptotic constants refer to the actual cap K. -/
theorem equal_block_critical_budget {m : ℕ→ℕ} (A : (i:ℕ)→Finset (Fin (m i+1)))
    (hk : Tendsto (fun i=>(A i).card) atTop atTop)
    (heq : ∀ᶠ i in atTop,(A i).card=(A i)ᶜ.card) :
    let N := fun i=>(m i:ℝ)+1
    let K := fun i=>cap (uniformSphere (m i+1)) (coords (m i+1)) (blockTarget (A i) (2/3))
    let B := fun i=>exp (N i*(log (9/8)/4))
    (∀ᶠ i in atTop,K i≠⊤) ∧
      ((fun i=>(K i).toReal) ~[atTop] fun i=>sqrt (π*N i)/(3*exp 1)*B i) ∧
      ((fun i=>B i/(K i).toReal) ~[atTop] fun i=>3*exp 1/sqrt (π*N i)) ∧
      Tendsto (fun i=>B i/(K i).toReal) atTop (𝓝 0) ∧
      (∀ᶠ i in atTop,B i < (K i).toReal) := by
  let N (i:ℕ) := (m i:ℝ)+1
  let K (i:ℕ) := cap (uniformSphere (m i+1)) (coords (m i+1)) (blockTarget (A i) (2/3))
  let B (i:ℕ) := exp (N i*(log (9/8)/4))
  have hN (i:ℕ) : 0<N i := by dsimp [N];positivity
  have hsize (i:ℕ) : ((A i).card:ℝ)+(A i)ᶜ.card=N i := by
    dsimp only [N];exact_mod_cast (A i).card_add_card_compl.trans (Fintype.card_fin _)
  have hhalf : ∀ᶠ i in atTop,((A i).card:ℝ)/N i=1/2 := by
    filter_upwards [heq] with i hi
    have hi' : ((A i).card:ℝ)=(A i)ᶜ.card := by exact_mod_cast hi
    apply (div_eq_iff (hN i).ne').mpr
    linarith [hsize i]
  have hl : Tendsto (fun i=>(A i)ᶜ.card) atTop atTop := hk.congr' heq
  have hsep : ∀ᶠ i in atTop,((A i).card:ℝ)/N i+1/12≤2/3 ∧ (2/3:ℝ)≤1-1/12 := by
    filter_upwards [hhalf] with i hi;rw [hi];norm_num
  obtain ⟨hfin,he⟩ := set_prefactor A (fun _=>2/3) hk hl (by norm_num : (0:ℝ)<1/12) hsep
  have he' : (fun i=>(K i).toReal) ~[atTop] fun i=>sqrt (π*N i)/(3*exp 1)*B i := by
    apply he.congr_right
    filter_upwards [hhalf] with i hi
    change prefactor (N i) (((A i).card:ℝ)/N i) (2/3)=_
    rw [hi,prefactor,Specht.equal_block_rate]
    norm_num only [show (2/3:ℝ)-1/2=1/6 by norm_num,show (1/2:ℝ)*(1-1/2)=1/4 by norm_num,
      show sqrt (1/4:ℝ)=1/2 by norm_num]
    dsimp only [B]
    ring
  have hb : B ~[atTop] B := IsEquivalent.refl
  have hratio : (fun i=>B i/(K i).toReal) ~[atTop] fun i=>3*exp 1/sqrt (π*N i) := by
    apply (hb.div he').congr_right
    exact Eventually.of_forall fun i=>by
      change B i/(sqrt (π*N i)/(3*exp 1)*B i) = _
      field_simp [(exp_pos _).ne', (show B i≠0 from (exp_pos _).ne'),(sqrt_pos.mpr (mul_pos pi_pos (hN i))).ne']
  have hNT : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun i => show ((A i).card:ℝ)≤N i by linarith [hsize i,show (0:ℝ)≤(A i)ᶜ.card by positivity])
    (tendsto_natCast_atTop_atTop.comp hk)
  have hST := Real.tendsto_sqrt_atTop.comp (hNT.const_mul_atTop pi_pos)
  have hlim : Tendsto (fun i=>B i/(K i).toReal) atTop (𝓝 0) :=
    hratio.symm.tendsto_nhds (hST.const_div_atTop _)
  refine ⟨hfin,he',hratio,hlim,?_⟩
  have hp : ∀ᶠ i in atTop, (K i).toReal≠0 := by
    obtain ⟨φ,hφ,hφK⟩ := he'.exists_eq_mul
    filter_upwards [hφK,hφ.eventually_const_lt (by norm_num : (0:ℝ)<1)] with i hi hi'
    change (K i).toReal=φ i*(sqrt (π*N i)/(3*exp 1)*B i) at hi
    rw [hi]
    exact (mul_pos hi' (mul_pos (div_pos (sqrt_pos.mpr (mul_pos pi_pos (hN i))) (by positivity))
      (exp_pos _))).ne'
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1),hp] with i hi hp'
  exact (div_lt_one (lt_of_le_of_ne ENNReal.toReal_nonneg hp'.symm)).mp hi

/-- For any rectangular polar isometry, crossing below the cap at b* yields
a strictly better finite-width matrix, at every sufficiently large width. -/
theorem equal_block_strict_improvement {m : ℕ→ℕ} (A : (i:ℕ)→Finset (Fin (m i+1)))
    (hk : Tendsto (fun i=>(A i).card) atTop atTop) (heq : ∀ᶠ i in atTop,(A i).card=(A i)ᶜ.card)
    {F : ℕ→Type*} [∀ i,NormedAddCommGroup (F i)] [∀ i,InnerProductSpace ℝ (F i)]
    (P : (i:ℕ)→Fin (m i+1)→F i) (hP : ∀ i,Orthonormal ℝ (P i)) :
    let B := fun i=>exp (((m i:ℝ)+1)*(log (9/8)/4))
    let H := fun i=>PolarSelector.prescribedPenalty 0 (B i) 1
    let C := fun i=>blockTarget (A i) (2/3)
    ∀ᶠ i in atTop, ∃ Q : Fin (m i+1)→F i,
      PolarSelector.loss (H i) (C i) (P i) Q < PolarSelector.loss (H i) (C i) (P i) (P i) := by
  obtain ⟨hfin,_,_,_,hbelow⟩ := equal_block_critical_budget A hk heq
  filter_upwards [hfin,hbelow,hk.eventually_gt_atTop 0,heq] with i hKi hBi hki hi
  let b := exp (((m i:ℝ)+1)*(log (9/8)/4))
  let B : ℝ≥0 := ⟨b,(exp_pos _).le⟩
  let C := blockTarget (A i) (2/3)
  have hl : (0:ℝ)<(A i)ᶜ.card := Nat.cast_pos.mpr (hi ▸ hki)
  have hK : (0:ℝ)<(A i).card := Nat.cast_pos.mpr hki
  have hsize : ((A i).card:ℝ)+(A i)ᶜ.card=((m i+1:ℕ):ℝ) := by
    exact_mod_cast (A i).card_add_card_compl.trans (Fintype.card_fin _)
  have htr : C.trace=1 := by
    rw [show C=blockTarget (A i) (2/3) from rfl,blockTarget,Matrix.trace_diagonal,UniformSlab.split_sum]
    rw [show ((m i+1:ℕ):ℝ)-(A i).card=(A i)ᶜ.card by linarith]
    field_simp
    norm_num
  have hH := PolarSelector.prescribed_slopes (a:=0) (b:=b) (by norm_num) (exp_pos _).le 1
  have ht := PolarSelector.threshold_iff C (P i) (hP i) _ hH.1 hH.2.1 (c:=1) zero_lt_one
    (A:=0) (B:=B) (τ:=1) (by simpa using htr) (by norm_num) hH.2.2.1 hH.2.2.2
  simp [PositiveSlope.adjusted] at ht
  by_contra! hw
  have hh := ht.mp hw
  have hrev := (ENNReal.toReal_le_toReal hKi ENNReal.coe_ne_top).mpr hh
  exact (not_le_of_gt hBi) hrev

end
end MuonOutlier.BetaMatrix
