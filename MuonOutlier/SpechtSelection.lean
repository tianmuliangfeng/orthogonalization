import MuonOutlier.SpechtVertex
import MuonOutlier.SpechtMesh

/-! Discrete maximizing spectra concentrate at the interior continuous maximizer. -/
namespace MuonOutlier.Specht
open Set Filter Real
open scoped Topology ENNReal
noncomputable section

def width (m : ℕ) : ℝ := ((m+1:ℕ):ℝ)
theorem width_top : Tendsto width atTop atTop := by
  change Tendsto (fun m : ℕ=>((m+1:ℕ):ℝ)) atTop atTop
  simpa only [Nat.cast_add,Nat.cast_one] using (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem fraction_mem {n : ℕ} [NeZero n] (A : Finset (Fin n)) : fraction A∈Icc 0 1 := by
  have hs : A.card≤n := by simpa using Finset.card_le_univ A
  exact ⟨by unfold fraction; positivity,(div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mpr
    (Nat.cast_le.mpr hs)⟩

def rounded {κ : ℝ} (hk : 1<κ) (m : ℕ) : Finset (Fin (m+1)) :=
  Finset.univ.map (Fin.castLEEmb (show ⌊width m*peak κ⌋₊≤m+1 by
    apply Nat.floor_le_of_le
    change width m*peak κ≤width m
    simpa using mul_le_mul_of_nonneg_left (peak_mem hk).2.le
      (show 0≤width m by unfold width; positivity)))

theorem rounded_distance {κ : ℝ} (hk : 1<κ) (m : ℕ) :
    |fraction (rounded hk m)-peak κ|≤1/width m := by
  have hh : 0<width m := by unfold width; positivity
  have hl := Nat.floor_le (mul_nonneg hh.le (peak_mem hk).1.le)
  have hu := Nat.lt_floor_add_one (width m*peak κ)
  have hc : (rounded hk m).card=⌊width m*peak κ⌋₊ := by simp [rounded]
  rw [fraction,hc,abs_le]
  change -(1/width m)≤_/width m-peak κ ∧ _/width m-peak κ≤1/width m
  constructor
  · apply (mul_le_mul_iff_left₀ hh).mp
    rw [sub_mul,div_mul_cancel₀ _ hh.ne',neg_mul,div_mul_cancel₀ _ hh.ne']
    linarith
  · apply (mul_le_mul_iff_left₀ hh).mp
    rw [sub_mul,div_mul_cancel₀ _ hh.ne',div_mul_cancel₀ _ hh.ne']
    linarith

theorem rounded_limit {κ : ℝ} (hk : 1<κ) : Tendsto (fun m=>fraction (rounded hk m)) atTop (𝓝 (peak κ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(width_top.const_div_atTop (1:ℝ)).eventually_lt_const hε] with m hm
  exact (rounded_distance hk m).trans_lt hm

theorem rounded_error {κ : ℝ} (hk : 1<κ) :
    Tendsto (fun m=>width m*(exponent κ (peak κ)-exponent κ (fraction (rounded hk m)))) atTop (𝓝 0) :=
  fine_mesh hk width_top (Eventually.of_forall (fun m=>⟨fraction_mem _,rounded_distance hk m⟩))

def maximizing {κ : ℝ} (hk : 1<κ) (m : ℕ) : Finset (Fin (m+1)) :=
  highs (Classical.choose (attained_corner (n:=m+1) hk.le))

theorem maximizing_cost {κ : ℝ} (hk : 1<κ) (m : ℕ) :
    cornerCap κ (vertex κ (maximizing hk m)) = maxCap (m+1) κ := by
  simp only [maximizing,vertex_highs]
  exact (Classical.choose_spec (attained_corner (n:=m+1) hk.le)).symm

theorem every_maximizing_limit {κ : ℝ} (hk : 1<κ) (D : (m:ℕ)→Finset (Fin (m+1)))
    (hD : ∀ᶠ m in atTop,cornerCap κ (vertex κ (D m))=maxCap (m+1) κ) :
    Tendsto (fun m=>fraction (D m)) atTop (𝓝 (peak κ)) := by
  let A := rounded hk
  let gap := fun (t:ℝ)=>exponent κ (peak κ)-exponent κ t
  have hs : Tendsto (fun m=>gap (fraction (A m))) atTop (𝓝 0) := by
    have h := (rounded_error hk).mul (tendsto_inv_atTop_zero.comp width_top)
    rw [zero_mul] at h
    apply h.congr (fun m=>?_ )
    change width m*gap (fraction (A m))*(width m)⁻¹=gap (fraction (A m))
    field_simp [show width m≠0 by unfold width; positivity]
  have herr : Tendsto (fun m=>log (500*width m)/width m) atTop (𝓝 0) := by
    have he := (width_top.const_div_atTop (log 500)).add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp width_top)
    rw [add_zero] at he
    apply he.congr (fun m=>?_ )
    rw [log_mul (by norm_num : (500:ℝ)≠0) (by unfold width; positivity),add_div]
    rfl
  apply coarse_localization hk (Eventually.of_forall (fun m=>fraction_mem _))
  apply squeeze_zero' (Eventually.of_forall (fun m=>(gap_bounds hk (fraction_mem (D m)).1).1)) _
    (show Tendsto (fun m=>gap (fraction (A m))+2*(log (500*width m)/width m)) atTop (𝓝 0) by
      simpa using hs.add (herr.const_mul 2))
  filter_upwards [eventually_ge_atTop 1,hD] with m hm hDm
  have HR := vertex_log_bounds hm hk.le (A m)
  have HD := vertex_log_bounds hm hk.le (D m)
  have hle : cornerCap κ (vertex κ (A m)) ≤ cornerCap κ (vertex κ (D m)) := by
    rw [hDm,maxCap_eq_corner hk.le]
    exact le_iSup _ _
  have he := HR.2.2.1.trans ((Real.log_le_log HR.2.1 (ENNReal.toReal_mono HD.1 hle)).trans HD.2.2.2)
  change width m*exponent κ (fraction (A m))/2 ≤ width m*exponent κ (fraction (D m))/2+log (500*width m) at he
  change gap (fraction (D m))≤_
  have hn : 0<width m := by unfold width; positivity
  apply (mul_le_mul_iff_left₀ hn).mp
  simp only [gap,add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
  linarith

theorem maximizing_limit {κ : ℝ} (hk : 1<κ) :
    Tendsto (fun m=>fraction (maximizing hk m)) atTop (𝓝 (peak κ)) :=
  every_maximizing_limit hk (maximizing hk) (Eventually.of_forall (maximizing_cost hk))

end
end MuonOutlier.Specht
