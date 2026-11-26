import MuonOutlier.SpectralMatrixCorollaries

/-! Splitting the Gaussian variational gain into a radius and an angular
optimization, including attainment at the sum of the optimal energies. -/
namespace MuonOutlier.GaussianAngular
open Set Real BlockDual LargeBudget SpectralMatrixLimit
open scoped BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] {θ s : J→ℝ}

theorem gaussian_min {b : ℝ} (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i) (hb : 0≤b) :
    let z := kktRoot θ s (parameter hθ hs b)
    z∈gaussianSet θ b ∧ IsMinOn (dualSq s) (gaussianSet θ b) z := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    simp only [parameter,lt_irrefl,dite_false,kktRoot_zero hθ,gaussian_zero_budget hθ]
    exact ⟨mem_singleton _,isMinOn_iff.mpr fun y hy=>by obtain rfl := mem_singleton_iff.mp hy; exact le_rfl⟩
  · obtain ⟨q,hq,_⟩ := gaussian_kkt hθ hs hp
    have he := (kkt_parameter_existsUnique hθ hs hp).unique (parameter_spec hθ hs hp) ⟨hq.1,hq.2.1⟩
    rw [he]
    exact ⟨hq.2.2.1,hq.2.2.2.1⟩

omit [Nonempty J] in
theorem dual_scaled {h : ℝ} (hh : 0<h) (s u : J→ℝ) :
    sqrt (dualSq s (fun j=>h*u j)) = sqrt (dualSq s u)/sqrt h := by
  rw [←sqrt_div' _ hh.le]
  congr 1
  unfold dualSq
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _=>by rw [div_div,mul_comm]

theorem radial_minimum {b : ℝ} (hθ : ∀ i,0<θ i) (hs : ∀ i,0<s i)
    (hθ1 : ∑ j, θ j=1) (hs1 : ∑ j,s j=1) (hb : 0≤b) :
    let z := kktRoot θ s (parameter hθ hs b)
    let h := ∑ j,z j
    let u := fun j=> z j / h
    h>0 ∧ radialRate h≤b ∧ u∈angularSet θ (b-radialRate h) ∧
      sqrt (dualSq s u)=angValue θ s (b-radialRate h) ∧
      LargeBudget.free hθ hs b=angValue θ s (b-radialRate h)/sqrt h ∧
      IsLeast ((fun t=> angValue θ s (b-radialRate t)/sqrt t) '' {t | 0<t ∧ radialRate t≤b})
        (LargeBudget.free hθ hs b) := by
  let z := kktRoot θ s (parameter hθ hs b)
  let h := ∑ j,z j
  let u := fun j=>z j/h
  have hz := gaussian_min hθ hs hb
  change z∈gaussianSet θ b ∧ IsMinOn _ _ z at hz
  have hh : 0<h := Finset.sum_pos (fun j _=>hz.1.1 j) Finset.univ_nonempty
  have hu j : 0<u j := div_pos (hz.1.1 j) hh
  have hsum : ∑ j,u j=1 := by unfold u; rw [←Finset.sum_div,div_self hh.ne']
  have hsame : (fun j=>h*u j)=z := funext fun j=>by dsimp [u];field_simp [hh.ne']
  have he := gaussian_rate_decomposition hθ hu hθ1 hsum hh
  rw [hsame] at he
  have hcost : radialRate h+angularRate θ u≤b := he ▸ hz.1.2
  have hrad : radialRate h≤b := by linarith [(angularRate_zero_iff hθ hu hθ1 hsum).1]
  have hm : u∈angularSet θ (b-radialRate h) := ⟨hu,hsum,by linarith⟩
  have hlo {t : ℝ} (ht : 0<t) (hr : radialRate t≤b) :
      LargeBudget.free hθ hs b ≤ angValue θ s (b-radialRate t)/sqrt t := by
    obtain ⟨w,hw,_,_,_,hmax,_⟩ := angular_optimum hs hs1 hθ hθ1 (sub_nonneg.mpr hr)
    have hv : angValue θ s (b-radialRate t)=sqrt (dualSq s w) := hmax.csSup_eq
    have heq := gaussian_rate_decomposition hθ hw.1 hθ1 hw.2.1 ht
    have hzw : (fun j=>t*w j)∈gaussianSet θ b := ⟨fun j=>mul_pos ht (hw.1 j),by linarith [hw.2.2]⟩
    rw [hv,←dual_scaled ht]
    exact sqrt_le_sqrt (isMinOn_iff.mp hz.2 _ hzw)
  obtain ⟨w,hw,hl,_,_,hmax,_⟩ := angular_optimum hs hs1 hθ hθ1 (sub_nonneg.mpr hrad)
  have hval : angValue θ s (b-radialRate h)=sqrt (dualSq s w) := hmax.csSup_eq
  have hle := hl.2 (mem_image_of_mem _ hm)
  change sqrt (dualSq s w) ≤ sqrt (dualSq s u) at hle
  have hfree : LargeBudget.free hθ hs b=sqrt (dualSq s u)/sqrt h := by
    rw [←dual_scaled hh,hsame];rfl
  have heq : sqrt (dualSq s u)=angValue θ s (b-radialRate h) := by
    refine le_antisymm ?_ (hval.symm ▸ hle)
    exact (div_le_div_iff_of_pos_right (sqrt_pos.mpr hh)).mp (hfree ▸ hlo hh hrad)
  rw [heq] at hfree
  exact ⟨hh,hrad,hm,heq,hfree,⟨⟨h,⟨hh,hrad⟩,hfree.symm⟩,by rintro _ ⟨t,ht,rfl⟩;exact hlo ht.1 ht.2⟩⟩

end
end MuonOutlier.GaussianAngular
