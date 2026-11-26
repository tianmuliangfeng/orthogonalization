import MuonOutlier.BetaFixedCutoff
import MuonOutlier.SpechtTail

/-! Fixed upper multiplicity and fixed level ratio, with the Haar matrix cap. -/
namespace MuonOutlier.BetaFixed
open Real ProbabilityTheory MeasureTheory Set Filter BetaCutoff BetaMatrix SphereGain SphereRotation Moments
open scoped Topology ENNReal
noncomputable section

theorem fixed_rank_threshold {m : ℕ→ℕ} {I : (i:ℕ)→ Fin 2→Type*} [∀ i j,Fintype (I i j)]
    (e : (i:ℕ)→(Σ j,I i j)≃Fin (m i+1)) {k:ℕ} (hk:0<k) {κ:ℝ} (hκ:1<κ)
    (hfixed : ∀ᶠ i in atTop,Fintype.card (I i 0)=k) (hN:Tendsto (fun i=>(m i:ℝ)+1) atTop atTop) :
    let N := fun i=>(m i:ℝ)+1
    let s := fun i=>κ*k/(κ*k+N i-k)
    let C := fun i=>cap (uniformSphere (m i+1)) (coords (m i+1)) (blockTarget (upperBlock (e i)) (s i))
    let μ := gammaMeasure ((k:ℝ)/2) (1/2)
    ∃ t, (t∈Ioo 0 (κ*k) ∧ tailMean μ t=κ*k) ∧
      (∀ u,u∈Ioo 0 (κ*k) → tailMean μ u=κ*k → u=t) ∧
      (∃ q:ℕ→ℝ, (∀ᶠ i in atTop, q i∈Ioo 0 (s i) ∧
        tailMean (betaMeasure ((k:ℝ)/2) ((N i-k)/2)) (q i)=s i ∧
        C i=((betaMeasure ((k:ℝ)/2) ((N i-k)/2)) (Ici (q i)))⁻¹) ∧
        Tendsto (fun i=>N i*q i) atTop (𝓝 t)) ∧
      Tendsto (fun i=>(C i).toReal) atTop (𝓝 ((μ.real (Ici t))⁻¹)) := by
  classical
  let N := fun i=>(m i:ℝ)+1
  let s := fun i=>κ*k/(κ*k+N i-k)
  let C := fun i=>cap (uniformSphere (m i+1)) (coords (m i+1)) (blockTarget (upperBlock (e i)) (s i))
  let a := (k:ℝ)/2
  let b := fun i=>(N i-k)/2
  let μ := gammaMeasure a (1/2)
  let ν := fun i=>betaMeasure a (b i)
  have hk0 : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have ha : 0<a := half_pos hk0
  have hfit (i:ℕ) : N i=2*(a+b i) := by dsimp only [a,b]; ring
  have hsub : Tendsto (fun i=>N i-k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro z
    filter_upwards [hN.eventually_gt_atTop (z+k)] with i hi
    change z+k<N i at hi
    linarith
  have hb : Tendsto b atTop atTop := hsub.atTop_div_const (by norm_num)
  have hkp : (k:ℝ)<κ*k := by nlinarith [mul_pos (sub_pos.mpr hκ) hk0]
  have hNS : Tendsto (fun i=>N i*s i) atTop (𝓝 (κ*k)) := by
    have hsmall := (tendsto_const_nhds (x:=κ*k-k)).div_atTop hN
    have h := (tendsto_const_nhds (x:=κ*(k:ℝ))).div (hsmall.const_add 1) (by norm_num)
    rw [add_zero,div_one] at h
    apply h.congr'
    filter_upwards [hN.eventually_gt_atTop (k:ℝ)] with i hi
    have hni := hk0.trans hi
    change κ*k/(1+(κ*k-k)/N i)=N i*(κ*k/(κ*k+N i-k))
    change 0<N i at hni
    rw [one_add_div hni.ne',div_div_eq_mul_div,show N i+(κ*k-k)=κ*k+N i-k by ring]
    ring
  have hsep : ∀ᶠ i in atTop,(k:ℝ)/N i<s i ∧ s i<1 := by
    filter_upwards [hN.eventually_gt_atTop (k:ℝ)] with i hi
    have hD : 0<κ*k+N i-k := by linarith
    constructor
    · apply (div_lt_div_iff₀ (hk0.trans hi) hD).mpr
      nlinarith [mul_pos (sub_pos.mpr hkp) (sub_pos.mpr hi)]
    · exact (div_lt_one hD).mpr (by linarith)
  let R := fun i (q:ℝ)=>q∈Ioo 0 (s i) ∧ tailMean (ν i) q=s i ∧ C i=(ν i (Ici q))⁻¹
  let q := fun i=>Classical.epsilon (R i)
  have hR : ∀ᶠ i in atTop,R i (q i) := by
    filter_upwards [hfixed,hsep,hN.eventually_gt_atTop (k:ℝ)] with i hi hsi hn
    have hsum : Fintype.card (I i 0)+Fintype.card (I i 1)=m i+1 := by
      simpa [Fintype.card_sigma,Fin.sum_univ_two] using Fintype.card_congr (e i)
    have hcard : (Fintype.card (I i 1):ℝ)=N i-k := by
      rw [hi] at hsum
      have hh : (k:ℝ)+(Fintype.card (I i 1):ℝ)=N i := by dsimp only [N]; exact_mod_cast hsum
      linarith
    have inst (j:Fin 2) : Nonempty (I i j) := by
      fin_cases j
      · exact Fintype.card_pos_iff.mp (hi ▸ hk)
      · apply Fintype.card_pos_iff.mp
        exact Nat.cast_pos.mp (hcard ▸ sub_pos.mpr hn)
    obtain ⟨v,hv,_⟩ := exact_threshold (e i) (s:=s i) (by simpa [hi,N] using hsi.1) hsi.2
    apply Classical.epsilon_spec
    exact ⟨v,by simpa only [R,ν,a,b,C,hi,hcard] using hv⟩
  obtain ⟨t,ht,hu⟩ := gamma_cutoff ha (show 2*a<κ*k by dsimp [a]; linarith)
  have hq := cutoff_limit ha ht.1 ht.2 hb hN (Eventually.of_forall hfit) hNS (by
    filter_upwards [hR,hsep] with i h hs
    exact ⟨hs.2,h.1,h.2.1⟩)
  refine ⟨t,ht,(fun u hu₁ hu₂=>hu u ⟨hu₁,hu₂⟩),⟨q,hR,hq⟩,?_⟩
  have hscale : Tendsto (fun i=>N i/(2*b i)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x:=a)).div_atTop hb).add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hb.eventually_gt_atTop 0] with i hi
    rw [hfit]; field_simp [hi.ne']
  have HP := (tail_limit ha hb hscale hN ht.1.1 hq).inv₀ (gamma_tail_pos ha ht.1.1.le).ne'
  apply HP.congr'
  filter_upwards [hR,hN.eventually_gt_atTop 0] with i h hi
  change ((ν i).real (Ici ((N i*q i)/N i)))⁻¹=(C i).toReal
  rw [mul_div_cancel_left₀ _ hi.ne',h.2.2,ENNReal.toReal_inv]
  rfl

end
end MuonOutlier.BetaFixed
