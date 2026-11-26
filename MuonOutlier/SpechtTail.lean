import MuonOutlier.SpechtVertex
import MuonOutlier.SpechtMesh

/-! Evaluating D.1 on an arbitrary converging sequence of binary spectra. -/
namespace MuonOutlier.Specht
open Set MeasureTheory Real Filter Asymptotics BetaMatrix SphereGain SphereRotation Moments
open scoped ENNReal Topology
noncomputable section

def label {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : Fin 2 := if i∈A then 0 else 1
abbrev Fiber {n : ℕ} (A : Finset (Fin n)) (j : Fin 2) := {i // label A i=j}

theorem upper_fiber {n : ℕ} (A : Finset (Fin n)) : Fintype.card (Fiber A 0)=A.card := by
  let e : Fiber A 0 ≃ A := Equiv.subtypeEquivRight (fun i=>by simp [label])
  simpa using Fintype.card_congr e

theorem lower_fiber {n : ℕ} (A : Finset (Fin n)) : Fintype.card (Fiber A 1)=Aᶜ.card := by
  let e : Fiber A 1 ≃ ↥(Aᶜ : Finset (Fin n)) := Equiv.subtypeEquivRight (fun i=>by simp [label])
  exact (Fintype.card_congr e).trans (Fintype.card_coe Aᶜ)

theorem fiber_block {m : ℕ} (A : Finset (Fin (m+1))) :
    upperBlock (Equiv.sigmaFiberEquiv (label A))=A := by
  ext i
  simp only [upperBlock,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩
    change x.val∈A
    simpa [label] using x.property
  · intro hi
    exact ⟨⟨i,by simp [label,hi]⟩,rfl⟩

theorem vertex_target {n : ℕ} [NeZero n] {κ : ℝ} (hk : 1≤κ) (A : Finset (Fin n))
    (ha : 0<A.card) (hb : 0<Aᶜ.card) :
    blockTarget A (upperMass κ (fraction A))=Matrix.diagonal (normalized (vertex κ A).val) := by
  have hn : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hθ : 0≤fraction A := by unfold fraction; positivity
  have hd : 0<mean κ (fraction A) := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk) hθ)
  have hkN : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hcard : (Aᶜ.card:ℝ)=n-A.card := by simp [Finset.card_compl,Nat.cast_sub hkN]
  have hd' : (n:ℝ)-A.card≠0 := hcard ▸ (Nat.cast_pos.mpr hb).ne'
  have hd'' : (A.card:ℝ)≠0 := (Nat.cast_pos.mpr ha).ne'
  unfold blockTarget
  congr 1; funext i
  rw [normalized,vertex_mass]
  simp only [vertex,upperMass]
  by_cases hi : i∈A
  · simp only [hi,ite_true,fraction]
    field_simp [hn.ne',hd.ne',hd'']
  · simp only [hi,ite_false,hcard]
    field_simp [hn.ne',hd.ne',hd']
    unfold mean fraction
    field_simp [hn.ne']
    ring

theorem upperMass_interior {κ t : ℝ} (hk : 1<κ) (ht : t∈Ioo 0 1) :
    t<upperMass κ t ∧ upperMass κ t<1 := by
  have hd : 0<mean κ t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk.le) ht.1.le)
  constructor
  · apply (lt_div_iff₀ hd).mpr
    unfold mean
    nlinarith [mul_pos (mul_pos (sub_pos.mpr hk) ht.1) (sub_pos.mpr ht.2)]
  · apply (div_lt_one hd).mpr
    unfold mean
    linarith [ht.2]

theorem vertex_tail {m : ℕ→ℕ} (A : (i:ℕ)→Finset (Fin (m i+1))) {κ t : ℝ} (hk : 1<κ)
    (ht : t∈Ioo 0 1) (hN : Tendsto (fun i=>((m i:ℝ)+1)) atTop atTop)
    (hθ : Tendsto (fun i=>fraction (A i)) atTop (𝓝 t)) :
    (fun i=>(cornerCap κ (vertex κ (A i))).toReal) ~[atTop] fun i=>
      BetaTail.prefactor ((m i:ℝ)+1) (fraction (A i)) (upperMass κ (fraction (A i))) := by
  classical
  let N := fun i=>(m i:ℝ)+1
  let θ := fun i=>fraction (A i)
  let s := fun i=>upperMass κ (θ i)
  have hNpos i : 0<N i := by dsimp only [N]; positivity
  have hkN i : N i*θ i=(A i).card := by
    simp only [θ,fraction,N,Nat.cast_add,Nat.cast_one]
    field_simp [(hNpos i).ne']
  have hlN i : N i*(1-θ i)=(A i)ᶜ.card := by
    have hsize := Finset.card_le_univ (A i)
    rw [Finset.card_compl,Nat.cast_sub hsize,Fintype.card_fin,mul_sub,mul_one,hkN]
    simp [N]
  have hkd : Tendsto (fun i=>Fintype.card (Fiber (A i) 0)) atTop atTop := by
    rw [←tendsto_natCast_atTop_iff (R:=ℝ)]
    simpa only [upper_fiber,←hkN] using hN.atTop_mul_pos ht.1 hθ
  have hld : Tendsto (fun i=>Fintype.card (Fiber (A i) 1)) atTop atTop := by
    rw [←tendsto_natCast_atTop_iff (R:=ℝ)]
    simpa only [lower_fiber,←hlN] using hN.atTop_mul_pos (sub_pos.mpr ht.2) (tendsto_const_nhds.sub hθ)
  have hd : 0<mean κ t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk.le) ht.1.le)
  have hs : Tendsto s atTop (𝓝 (upperMass κ t)) :=
    ((tendsto_const_nhds.mul hθ).div (tendsto_const_nhds.add (tendsto_const_nhds.mul hθ)) hd.ne')
  obtain ⟨hu,hu'⟩ := upperMass_interior hk ht
  let ε := min (upperMass κ t-t) (1-upperMass κ t)/2
  have hε : 0<ε := half_pos (lt_min (sub_pos.mpr hu) (sub_pos.mpr hu'))
  have hse : ε<upperMass κ t-t := by dsimp only [ε]; linarith [min_le_left (upperMass κ t-t) (1-upperMass κ t)]
  have hse' : ε<1-upperMass κ t := by dsimp only [ε]; linarith [min_le_right (upperMass κ t-t) (1-upperMass κ t)]
  have hsep := ((hs.sub hθ).eventually_const_lt hse).and ((tendsto_const_nhds.sub hs).eventually_const_lt hse')
  have h := critical_prefactor (fun i=>Equiv.sigmaFiberEquiv (label (A i))) s hkd hld hε (by
    filter_upwards [hsep] with i hi
    rw [upper_fiber]
    have he : ↑(A i).card / ((m i:ℝ)+1)=θ i := by simp [θ,fraction]
    rw [he]
    change ε<s i-θ i ∧ ε<1-s i at hi
    constructor <;> linarith [hi.1,hi.2])
  apply (h.2.congr_left ?_).congr_right ?_
  · filter_upwards [hkd.eventually_gt_atTop 0,hld.eventually_gt_atTop 0] with i h₁ h₂
    rw [upper_fiber] at h₁
    rw [lower_fiber] at h₂
    rw [fiber_block,vertex_target hk.le _ h₁ h₂]
    rfl
  · exact Eventually.of_forall fun i=>by simp [fraction,s,θ,upper_fiber]

end
end MuonOutlier.Specht
