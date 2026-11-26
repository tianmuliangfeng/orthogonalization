import MuonOutlier.BetaPrefactor
import MuonOutlier.BetaStirling

/-! The critical prefactor of Proposition D.1 for actual two-block matrix spectra. -/
namespace MuonOutlier.BetaMatrix
open MeasureTheory ProbabilityTheory Filter Set Real SphereGain SphereRotation Moments BetaCutoff BetaTail Asymptotics
open scoped ENNReal Topology
noncomputable section

/-- Equation (D.1). The two block sizes tend to infinity independently,
and the target block mass and dimension fraction may vary at each width. -/
theorem critical_prefactor {m : ℕ→ℕ} {I : (i : ℕ) → Fin 2 → Type*}
    [∀ i j,Fintype (I i j)]
    (e : (i:ℕ) → (Σ j,I i j) ≃ Fin (m i+1)) (s : ℕ→ℝ)
    (hk : Tendsto (fun i=>Fintype.card (I i 0)) atTop atTop)
    (hl : Tendsto (fun i=>Fintype.card (I i 1)) atTop atTop)
    {ε:ℝ} (hε : 0<ε) (hsep : ∀ᶠ i in atTop,
      (Fintype.card (I i 0):ℝ)/((m i:ℝ)+1)+ε≤s i ∧ s i≤1-ε) :
    let C := fun i => cap (uniformSphere (m i+1)) (coords (m i+1)) (blockTarget (upperBlock (e i)) (s i))
    (∀ᶠ i in atTop,C i≠⊤) ∧
    ((fun i=>(C i).toReal) ~[atTop] fun i=>
      prefactor ((m i:ℝ)+1) ((Fintype.card (I i 0):ℝ)/((m i:ℝ)+1)) (s i)) := by
  classical
  let k := fun i=>Fintype.card (I i 0)
  let l := fun i=>Fintype.card (I i 1)
  let a := fun i=>(k i:ℝ)/2
  let b := fun i=>(l i:ℝ)/2
  let N := fun i=>(m i:ℝ)+1
  let θ := fun i=>(k i:ℝ)/N i
  let μ := fun i=>betaMeasure (a i) (b i)
  let C := fun i=>cap (uniformSphere (m i+1)) (coords (m i+1)) (blockTarget (upperBlock (e i)) (s i))
  have hn (i:ℕ) : (k i:ℝ)+(l i:ℝ)=N i := by
    have h : k i+l i=m i+1 := by
      simpa [k,l,Fintype.card_sigma,Fin.sum_univ_two] using Fintype.card_congr (e i)
    dsimp only [N]; exact_mod_cast h
  have he (i:ℕ) : 2*(a i+b i)=N i := by dsimp only [a,b]; linarith [hn i]
  have hθ (i:ℕ) : shape (a i) (b i)=θ i := by
    have hi : a i+b i=N i/2 := by linarith [he i]
    simp only [shape,θ,hi,a]
    field_simp
  let R := fun i (q:ℝ)=> q∈Ioo 0 (s i) ∧ tailMean (μ i) q=s i ∧ C i=(μ i (Ici q))⁻¹
  let q := fun i=>Classical.epsilon (R i)
  have hR : ∀ᶠ i in atTop,R i (q i) := by
    filter_upwards [hsep,hk.eventually_gt_atTop 0,hl.eventually_gt_atTop 0] with i hi hik hil
    have inst (j : Fin 2) : Nonempty (I i j) := by
      fin_cases j
      · exact Fintype.card_pos_iff.mp hik
      · exact Fintype.card_pos_iff.mp hil
    apply Classical.epsilon_spec
    obtain ⟨v,hv,_⟩ := exact_threshold (e i) (show _<s i by linarith [hi.1]) (show s i<1 by linarith [hi.2])
    exact ⟨v,hv⟩
  have haT : Tendsto a atTop atTop := by
    exact (tendsto_natCast_atTop_atTop.comp hk).atTop_div_const (by norm_num)
  have hbT : Tendsto b atTop atTop := by
    exact (tendsto_natCast_atTop_atTop.comp hl).atTop_div_const (by norm_num)
  have hD : Tendsto (fun i=>a i+b i) atTop atTop :=
    tendsto_atTop_mono (fun i=>le_add_of_nonneg_right (show 0≤b i by dsimp [b]; positivity)) haT
  have hroot : ∀ᶠ i in atTop,q i∈Ioo 0 (s i) ∧ tailMean (μ i) (q i)=s i :=
    hR.mono fun _ h=>⟨h.1,h.2.1⟩
  have hs : ∀ᶠ i in atTop,2*(ε/2)≤s i-shape (a i) (b i) ∧ s i≤1-ε/2 := by
    filter_upwards [hsep] with i hi
    rw [hθ]
    change θ i+ε≤s i ∧ _ at hi
    constructor <;> linarith [hi.1,hi.2]
  have hq : ∀ᶠ i in atTop,q i∈Ioo 0 1 := by
    filter_upwards [hroot,hsep] with i h h'
    exact ⟨h.1.1,h.1.2.trans (by linarith [h'.2])⟩
  have hPDF := BetaStirling.beta_density_equivalent hk hl q hq
  have hd : (fun i => betaPDFReal (a i) (b i) (q i)) ~[atTop]
      fun i=>densityScale (2*(a i+b i)) (shape (a i) (b i)) (q i) := by
    apply hPDF.congr_right (Eventually.of_forall fun i=>?_ )
    change BetaStirling.densityApprox (k i) (l i) (q i)=_
    rw [he,hθ]
    simp only [BetaStirling.densityApprox,hn,densityScale,θ]
  have heq := inverse_tail_equivalent hD (haT.eventually_gt_atTop 1) (hbT.eventually_gt_atTop 1)
    (half_pos hε) hs hroot hd
  have hc : ∀ᶠ i in atTop,C i≠⊤ ∧ ((μ i).real (Ici (q i)))⁻¹=(C i).toReal := by
    filter_upwards [hR,hq,haT.eventually_gt_atTop 0,hbT.eventually_gt_atTop 0] with i h hqi ha0 hb0
    have := isProbabilityMeasureBeta ha0 hb0
    have hp := tail_mass ha0 hb0 ⟨hqi.1.le,hqi.2⟩
    rw [h.2.2]
    exact ⟨ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hp).1.ne', (ENNReal.toReal_inv _).symm⟩
  refine ⟨hc.mono fun _ h=>h.1,(heq.congr_left (hc.mono fun _ h=>h.2)).congr_right ?_⟩
  exact Eventually.of_forall fun i=>by
    change prefactor (2*(a i+b i)) (shape (a i) (b i)) (s i) = prefactor (N i) (θ i) (s i)
    rw [he,hθ]

end
end MuonOutlier.BetaMatrix

