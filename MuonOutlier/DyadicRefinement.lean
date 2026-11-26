import MuonOutlier.DyadicBlockValues
import MuonOutlier.SpectralMatrixLimit
/-! Merging adjacent dyadic cells decreases both variational dual costs. -/
namespace MuonOutlier.DyadicSpectrum
open MeasureTheory Set Real BlockDual SpectralMatrixLimit
open scoped BigOperators
noncomputable section

def children (n : ℕ) : Fin (2^n) × Fin 2 ≃ Fin (2^(n+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)

def merge {n : ℕ} (u : Fin (2^(n+1)) → ℝ) (j : Fin (2^n)) :=
  u (children n (j,0)) + u (children n (j,1))

theorem merge_sum {n : ℕ} (u : Fin (2^(n+1)) → ℝ) : ∑ j, merge u j = ∑ i,u i := by
  rw [←(children n).sum_comp u,Fintype.sum_prod_type]
  simp [Fin.sum_univ_two,merge]

theorem merge_pos {n : ℕ} {u : Fin (2^(n+1)) → ℝ} (hu : ∀ i,0<u i) (j) : 0<merge u j :=
  add_pos (hu _) (hu _)

theorem weight_half (n : ℕ) (j : Fin (2^n)) (k : Fin 2) :
    weight (n+1) (children n (j,k)) = weight n j/2 := by unfold weight;rw [pow_succ];ring

theorem merge_weight (n : ℕ) : merge (weight (n+1)) = weight n := by
  funext j;unfold merge;rw [weight_half,weight_half];ring

theorem merge_mass {a : ℝ → ℝ} (ha : Integrable a unitLaw) (n : ℕ) :
    merge (mass a (n+1)) = mass a n := by
  funext j
  let c r := cell (n+1) (children n (j,r))
  have hU : c 0 ∪ c 1 = cell n j := by
    ext x
    have h := code_parent n x
    change (code (n+1) x = ((0:Fin 2).val+2*j.val:ℕ) ∨ code (n+1) x = ((1:Fin 2).val+2*j.val:ℕ)) ↔ code n x = (j.val:ℤ)
    simp only [Fin.val_zero,Fin.val_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,zero_add]
    omega
  have hd : Disjoint (c 0) (c 1) := cells_disjoint (n+1) (fun h =>
    (show (0:Fin 2) ≠ 1 by decide) (congrArg Prod.snd ((children n).injective h)))
  unfold merge mass
  rw [←setIntegral_union hd (filtration.le _ _ (cell_level _ _)) ha.integrableOn ha.integrableOn,hU]

private theorem log_pair {u v d : ℝ} (hu : 0<u) (hv : 0<v) (hd : 0<d) :
    (2*d)*log ((2*d)/(u+v)) ≤ d*log (d/u)+d*log (d/v) := by
  have hs := add_pos hu hv
  have h₂ : (0:ℝ)<2 := by norm_num
  have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos h₂ hu) hs)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos h₂ hv) hs)
  rw [Real.log_div (mul_pos h₂ hu).ne' hs.ne',Real.log_mul h₂.ne' hu.ne'] at h1
  rw [Real.log_div (mul_pos h₂ hv).ne' hs.ne',Real.log_mul h₂.ne' hv.ne'] at h2
  have he : 2*u/(u+v)+2*v/(u+v)=2 := by field_simp
  rw [Real.log_div (mul_pos h₂ hd).ne' hs.ne',Real.log_mul h₂.ne' hd.ne',
    Real.log_div hd.ne' hu.ne',Real.log_div hd.ne' hv.ne']
  nlinarith [mul_nonneg hd.le (show 0≤ 2*log (u+v)-2*log 2-log u-log v by linarith)]

private theorem quadratic_pair {u v : ℝ} (hu : 0<u) (hv : 0<v) (x y : ℝ) :
    (x+y)^2/(u+v) ≤ x^2/u+y^2/v := by
  field_simp [hu,hv,add_pos hu hv]
  nlinarith [sq_nonneg (v*x-u*y)]

theorem merge_angular_rate {n : ℕ} {u : Fin (2^(n+1)) → ℝ} (hu : ∀ i,0<u i) :
    angularRate (weight n) (merge u) ≤ angularRate (weight (n+1)) u := by
  unfold angularRate
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [←merge_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [merge,weight_half]
  convert log_pair (hu (children n (j,0))) (hu (children n (j,1))) (div_pos (weight_pos j) (by norm_num : (0:ℝ)<2)) using 1
  ring_nf

theorem merge_dual {n : ℕ} {u : Fin (2^(n+1)) → ℝ} (hu : ∀ i,0<u i) (s : Fin (2^(n+1)) → ℝ) :
    dualSq (merge s) (merge u) ≤ dualSq s u := by
  unfold dualSq;rw [← merge_sum]
  exact Finset.sum_le_sum fun j _ => quadratic_pair (hu _) (hu _) _ _

private theorem gaussian_rate_split {ι : Type*} [Fintype ι] {θ u : ι → ℝ}
    (hθ : ∀ i, 0<θ i) (hu : ∀ i, 0<u i) :
    gaussianRate θ u = ((∑ i, u i)-(∑ i, θ i))/2 + angularRate θ u := by
  unfold gaussianRate angularRate
  have he (i : ι) : u i-θ i-θ i*log (u i/θ i) = (u i-θ i)+θ i*log (θ i/u i) := by
    rw [Real.log_div (hu i).ne' (hθ i).ne',Real.log_div (hθ i).ne' (hu i).ne'];ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib];ring

theorem merge_gaussian_rate {n : ℕ} {u : Fin (2^(n+1)) → ℝ} (hu : ∀ i,0<u i) :
    gaussianRate (weight n) (merge u) ≤ gaussianRate (weight (n+1)) u := by
  rw [gaussian_rate_split weight_pos (merge_pos hu),gaussian_rate_split weight_pos hu,merge_sum,weight_sum,weight_sum]
  exact add_le_add le_rfl (merge_angular_rate hu)

theorem gaussian_minimum {ι : Type*} [Fintype ι] [Nonempty ι] {s θ : ι → ℝ}
    (hs : ∀ i,0<s i) (hθ : ∀ i,0<θ i) {b : ℝ} (hb : 0≤b) :
    let u := kktRoot θ s (LargeBudget.parameter hθ hs b)
    u ∈ gaussianSet θ b ∧ IsMinOn (dualSq s) (gaussianSet θ b) u := by
  rcases hb.eq_or_lt with hb | hb
  · subst b
    rw [gaussian_zero_budget hθ]
    simp [LargeBudget.parameter,kktRoot_zero hθ,isMinOn_iff]
  obtain ⟨q,⟨hq,hbq,hin,hmin,_⟩,_⟩ := gaussian_kkt hθ hs hb
  have hqp := (kkt_parameter_existsUnique hθ hs hb).unique ⟨hq,hbq⟩ (LargeBudget.parameter_spec hθ hs hb)
  simpa only [←hqp] using And.intro hin hmin

theorem gaussian_free_mono {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    {b : ℝ} (hb : 0≤b) : Monotone (fun n => LargeBudget.free (@weight_pos n) (@mass_pos a ha hp n) b) := by
  apply monotone_nat_of_le_succ
  intro n
  let u := kktRoot (weight (n+1)) (mass a (n+1))
    (LargeBudget.parameter (@weight_pos (n+1)) (@mass_pos a ha hp (n+1)) b)
  have h := gaussian_minimum (@mass_pos a ha hp (n+1)) weight_pos hb
  have hin : u ∈ gaussianSet _ b := h.1
  have hm := gaussian_minimum (@mass_pos a ha hp n) weight_pos hb
  have hmem : merge u ∈ gaussianSet (weight n) b := ⟨merge_pos hin.1,(merge_gaussian_rate hin.1).trans hin.2⟩
  apply sqrt_le_sqrt
  apply (isMinOn_iff.mp hm.2 (merge u) hmem).trans
  rw [←merge_mass ha n]
  exact merge_dual hin.1 _

theorem sphere_free_mono {a : ℝ → ℝ} (ha : Integrable a unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x)
    (hm : ∫ x, a x ∂unitLaw = 1) {b : ℝ} (hb : 0≤b) :
    Monotone (fun n => angValue (weight n) (mass a n) b) := by
  have hs (n) : ∑ i, mass a n i = 1 := (integral_cells ha n).symm.trans hm
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨u,hu,hmin,_,_,hmax,_,_⟩ := angular_optimum (@mass_pos a ha hp n) (hs n) weight_pos (weight_sum n) hb
  obtain ⟨v,hv,_,_,_,hvmax,_,_⟩ := angular_optimum (@mass_pos a ha hp (n+1)) (hs _) weight_pos (weight_sum _) hb
  have hmemb : merge v ∈ angularSet (weight n) b := ⟨merge_pos hv.1,(merge_sum v).trans hv.2.1,
    (merge_angular_rate hv.1).trans hv.2.2⟩
  unfold angValue
  rw [hmax.csSup_eq,hvmax.csSup_eq]
  apply (hmin.2 ⟨merge v,hmemb,rfl⟩).trans
  apply sqrt_le_sqrt
  rw [←merge_mass ha n]
  exact merge_dual hv.1 _

end
end MuonOutlier.DyadicSpectrum
