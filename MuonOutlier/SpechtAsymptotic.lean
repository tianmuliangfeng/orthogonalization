import MuonOutlier.SpechtTail
import MuonOutlier.SpechtSelection

/-! Sharp equivalent for the spherical density cap at prescribed condition number. -/
namespace MuonOutlier.Specht
open Set Filter Real Asymptotics
open scoped Topology ENNReal
noncomputable section

def amplitude (κ t : ℝ) := (upperMass κ t-t)*sqrt π/(exp 1*sqrt (t*(1-t)))

theorem amplitude_pos {κ t : ℝ} (hk : 1<κ) (ht : t∈Ioo 0 1) : 0<amplitude κ t :=
  div_pos (mul_pos (sub_pos.mpr (upperMass_interior hk ht).1) (sqrt_pos.mpr pi_pos))
    (mul_pos (exp_pos _) (sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))))

theorem prefactor_vertex {κ t N : ℝ} (hk : 1<κ) (ht : t∈Ioo 0 1) :
    BetaTail.prefactor N t (upperMass κ t)=amplitude κ t*(sqrt N*exp (N*exponent κ t/2)) := by
  rw [BetaTail.prefactor,vertex_rate hk ht,amplitude,sqrt_mul pi_pos.le,mul_div_assoc']
  ring

theorem normalized_vertex_limit {κ t : ℝ} (A : (m:ℕ)→Finset (Fin (m+1))) (hk : 1<κ)
    (ht : t∈Ioo 0 1) (hθ : Tendsto (fun m=>fraction (A m)) atTop (𝓝 t)) :
    Tendsto (fun m=>(cornerCap κ (vertex κ (A m))).toReal/
      (sqrt (width m)*exp (width m*exponent κ (fraction (A m))/2))) atTop (𝓝 (amplitude κ t)) := by
  let θ := fun m=>fraction (A m)
  let f := fun m=>BetaTail.prefactor (width m) (θ m) (upperMass κ (θ m))
  have hw : Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have he := vertex_tail A hk ht hw hθ
  have he' : (fun m=>(cornerCap κ (vertex κ (A m))).toReal) ~[atTop] f := by
    apply he.congr_right (Eventually.of_forall fun m=>?_ )
    simp [f,width,θ]
  have hi : ∀ᶠ m in atTop, θ m∈Ioo 0 1 := hθ.eventually (Ioo_mem_nhds ht.1 ht.2)
  have h0 : ∀ᶠ m in atTop,f m≠0 := by
    filter_upwards [hi] with m hm
    dsimp only [f]; rw [prefactor_vertex hk hm]
    have hn : 0<width m := by unfold width; positivity
    exact (mul_pos (amplitude_pos hk hm) (mul_pos (sqrt_pos.mpr hn) (exp_pos _))).ne'
  have hd : 0<mean κ t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk.le) ht.1.le)
  have hu : Tendsto (fun m=>upperMass κ (θ m)) atTop (𝓝 (upperMass κ t)) :=
    ((tendsto_const_nhds.mul hθ).div (tendsto_const_nhds.add (tendsto_const_nhds.mul hθ)) hd.ne')
  have ha : Tendsto (fun m=>amplitude κ (θ m)) atTop (𝓝 (amplitude κ t)) :=
    (((hu.sub hθ).mul_const _).div (tendsto_const_nhds.mul ((hθ.mul (tendsto_const_nhds.sub hθ)).sqrt))
      (mul_pos (exp_pos _) (sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2)))).ne')
  have H := ((isEquivalent_iff_tendsto_one h0).mp he').mul ha
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [hi] with m hm
  change _/f m*amplitude κ (θ m)=_
  dsimp only [f]
  rw [prefactor_vertex hk hm]
  have hn : 0<width m := by unfold width; positivity
  field_simp [(amplitude_pos hk hm).ne',(sqrt_pos.mpr hn).ne',(exp_pos _).ne']
  ring

theorem sharp_maximum {κ : ℝ} (hk : 1<κ) :
    (∀ᶠ m in atTop,maxCap (m+1) κ≠⊤) ∧
    (fun m=>(maxCap (m+1) κ).toReal) ~[atTop] fun m=>
      (upperMass κ (peak κ)-peak κ)*sqrt (π*width m)/(exp 1*sqrt (peak κ*(1-peak κ)))*
        constant κ^(width m/2) := by
  let A := rounded hk
  let D := maximizing hk
  let g := exponent κ
  let t := peak κ
  let u := amplitude κ t
  let θ := fun (m:ℕ)=>fraction (A m)
  let η := fun (m:ℕ)=>fraction (D m)
  let base := fun m=>sqrt (width m)*exp (width m*g t/2)
  let ratio := fun (J:(m:ℕ)→Finset (Fin (m+1))) m=>(cornerCap κ (vertex κ (J m))).toReal/
    (sqrt (width m)*exp (width m*g (fraction (J m))/2))
  have hn m : 0<width m := by unfold width; positivity
  have hu : 0<u := amplitude_pos hk (peak_mem hk)
  have hbase m : 0<base m := mul_pos (sqrt_pos.mpr (hn m)) (exp_pos _)
  have hlow : Tendsto (ratio A) atTop (𝓝 u) := normalized_vertex_limit A hk (peak_mem hk) (rounded_limit hk)
  have hhigh : Tendsto (ratio D) atTop (𝓝 u) := normalized_vertex_limit D hk (peak_mem hk) (maximizing_limit hk)
  have hfin : ∀ᶠ m in atTop,maxCap (m+1) κ≠⊤ := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact maximizing_cost hk m ▸ (vertex_log_bounds hm hk.le (D m)).1
  have herr := (rounded_error hk).neg.div_const 2
  have hcorr : Tendsto (fun m=>exp (-(width m*(g t-g (θ m)))/2)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,neg_zero,zero_div,exp_zero,g,t,θ,A] using
      Real.continuous_exp.continuousAt.tendsto.comp herr
  have hlo := hlow.mul hcorr
  rw [mul_one] at hlo
  have hgain : Tendsto (fun m=>(maxCap (m+1) κ).toReal/base m) atTop (𝓝 u) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhigh
    · filter_upwards [hfin] with m hm
      have hl : cornerCap κ (vertex κ (A m))≤maxCap (m+1) κ := by rw [maxCap_eq_corner hk.le]; exact le_iSup _ _
      apply le_trans _ (div_le_div_of_nonneg_right (ENNReal.toReal_mono hm hl) (hbase m).le)
      apply le_of_eq
      change _/(sqrt (width m)*exp (width m*g (θ m)/2))*exp (-(width m*(g t-g (θ m)))/2)=_/base m
      rw [show -(width m*(g t-g (θ m)))/2=width m*g (θ m)/2-width m*g t/2 by ring,exp_sub]
      dsimp only [base]
      field_simp [(exp_pos _).ne',(sqrt_pos.mpr (hn m)).ne']
    · apply Eventually.of_forall
      intro m
      rw [←maximizing_cost hk m]
      apply div_le_div_of_nonneg_left ENNReal.toReal_nonneg (mul_pos (sqrt_pos.mpr (hn m)) (exp_pos _))
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      apply exp_le_exp.mpr
      have h := (gap_bounds hk (fraction_mem (D m)).1).1
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (hn m).le) (by norm_num)
  refine ⟨hfin, isEquivalent_of_tendsto_one ?_⟩
  have hh := hgain.div_const u
  rw [div_self hu.ne'] at hh
  apply hh.congr (fun m=>?_ )
  have hc : 0<constant κ := mul_pos (div_pos (sub_pos.mpr hk) (mul_pos (exp_pos _) (log_pos hk)))
    (rpow_pos_of_pos (zero_lt_one.trans hk) _)
  simp only [Pi.div_apply]
  rw [rpow_def_of_pos hc,←peak_exponent hk,sqrt_mul pi_pos.le]
  rw [div_div]
  congr 1
  dsimp only [base,u,t,g,amplitude]
  ring

end
end MuonOutlier.Specht
