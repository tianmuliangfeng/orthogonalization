import MuonOutlier.DiagonalMoments
import MuonOutlier.LogRate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Explicit axial densities for the spectrum with one small eigenvalue.
Writing u for the squared first coordinate, the ellipsoid integral gives the
transform E[(1+s u)^(-n/2)]. Its derivative identifies the anisotropic
second moment of the related density with exponent -n/2-1. -/
namespace MuonOutlier.OutlierThreshold
open MeasureTheory Filter SphereGain
open scoped Topology NNReal ENNReal

noncomputable section

abbrev D (m : ℕ) := Direction (m+1)
def u {m : ℕ} (z : D m) : ℝ := coord 0 z ^ 2
def exponent (m : ℕ) : ℝ := -(((m+1 : ℕ):ℝ)/2)
def kernel {m : ℕ} (s k : ℝ) (z : D m) : ℝ := (1+s*u z)^k
def response (s : ℝ) : ℝ := (1+s)^(-(1/2:ℝ))

theorem u_bounds {m : ℕ} (z : D m) : 0 ≤ u z ∧ u z ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [← coord_sq_sum z]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (coord i z)) (Finset.mem_univ 0)

theorem kernel_cont {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : ℝ) :
    Continuous (kernel (m := m) s k) := by
  apply Continuous.rpow_const (by unfold u; fun_prop)
  intro z
  exact Or.inl (ne_of_gt (by linarith [mul_nonneg hs (u_bounds z).1]))

theorem transform (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ z : D m, kernel s (exponent m) z ∂uniformSphere (m+1)) = response s := by
  let t : Fin (m+1) → ℝ := fun i => if i = 0 then (1+s)⁻¹ else 1
  have ht : ∀ i, 0 < t i := by
    intro i
    by_cases hi : i = 0 <;> simp [t, hi, show 0 < 1+s by linarith]
  have hsum (z : D m) : ∑ i, coord i z ^ 2 / t i = 1 + s*u z := by
    have hz := coord_sq_sum z
    rw [Fin.sum_univ_succ] at hz ⊢
    simp only [t, ite_eq_left rfl, div_inv_eq_mul, Fin.succ_ne_zero, ite_false, div_one]
    unfold u
    linarith
  have h := SphereEllipsoid.uniform_diag_inverse_power m t ht
  simp_rw [hsum] at h
  rw [Fin.prod_univ_succ] at h
  unfold response
  rw [Real.rpow_neg (by linarith : 0 ≤ 1+s), ← Real.sqrt_eq_rpow]
  simpa [kernel, exponent, t, Real.sqrt_inv] using h

theorem kernel_deriv {m : ℕ} (z : D m) {s : ℝ} (hs : 0 ≤ s) (k : ℝ) :
    HasDerivAt (fun y => kernel y k z) (u z * k * kernel s (k-1) z) s := by
  have hbase : HasDerivAt (fun y : ℝ => 1+y*u z) (u z) s := by
    convert! (hasDerivAt_const s (1:ℝ)).add ((hasDerivAt_id s).mul_const (u z)) using 1
    simp
  exact hbase.rpow_const (Or.inl (ne_of_gt (by linarith [mul_nonneg hs (u_bounds z).1])))

theorem differentiated_transform (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ z : D m, u z * kernel s (exponent m - 1) z ∂uniformSphere (m+1)) =
      response s / (((m+1 : ℕ):ℝ) * (1+s)) := by
  let k := exponent m
  have hk : k ≤ 0 := by unfold k exponent; exact neg_nonpos.mpr (by positivity)
  have cont (t : ℝ) (ht : 0 ≤ t) : Continuous (kernel (m := m) t k) := kernel_cont ht _
  have hsup : ∀ z : D m, ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖u z * k * kernel t (k-1) z‖ ≤ -k := by
    intro z t ht
    have hb : 1 ≤ 1 + t * u z := by linarith [mul_nonneg ht.le (u_bounds z).1]
    have hp : 0 ≤ kernel t (k-1) z := Real.rpow_nonneg (by linarith) _
    have h₁ : kernel t (k-1) z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (u_bounds z).1 hk) hp)]
    have hlu : u z * kernel t (k-1) z ≤ 1 :=
      (mul_le_mul_of_nonneg_left h₁ (u_bounds z).1).trans (by simpa using (u_bounds z).2)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hlu)]
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := uniformSphere (m+1)) (s := Set.Ioi 0) (x₀ := s)
    (F := fun t (z : D m) => kernel t k z)
    (F' := fun t z => u z * k * kernel t (k-1) z) (bound := fun _ => -k)
    (lt_mem_nhds hs) ((lt_mem_nhds hs).mono fun t ht => (cont t ht.le).aestronglyMeasurable)
    ((cont _ hs.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((by unfold u; fun_prop : Continuous (fun z : D m => u z * k)).mul
      (kernel_cont hs.le _)).aestronglyMeasurable)
    (Eventually.of_forall hsup) (integrable_const _) (Eventually.of_forall fun z t ht =>
      kernel_deriv z ht.le k)
  have hp : 0 < 1+s := by linarith
  have hbase : HasDerivAt (fun y : ℝ => 1+y) 1 s := by
    simpa only [Pi.add_def, id_eq, zero_add] using! (hasDerivAt_const s (1:ℝ)).add (hasDerivAt_id s)
  have hres : HasDerivAt response ((-(1/2:ℝ)) * (response s/(1+s))) s := by
    unfold response
    simpa only [Real.rpow_sub_one hp.ne', one_mul] using
      (hbase.rpow_const (p := -(1/2:ℝ)) (Or.inl hp.ne'))
  have hevent : (fun t => ∫ z : D m, kernel t k z ∂uniformSphere (m+1)) =ᶠ[𝓝 s] response :=
    (lt_mem_nhds hs).mono (fun t ht => transform m ht.le)
  have eq := hdiff.2.unique (hres.congr_of_eventuallyEq hevent)
  have heq (z : D m) : u z * k * kernel s (k-1) z = k * (u z * kernel s (k-1) z) := by ring
  simp_rw [heq] at eq
  rw [integral_const_mul] at eq
  change -( ((m+1 : ℕ):ℝ)/2) * _ = _ at eq
  change _ = response s / (((m+1 : ℕ):ℝ) * (1+s))
  apply (eq_div_iff (mul_pos (by positivity) hp).ne').2
  field_simp [hp.ne'] at eq
  linarith
def axisScale (m : ℕ) (x : ℝ) : ℝ := ((m:ℝ)+1) * (1-x) / (m*x)
def height (s x : ℝ) : ℝ := x * (1+s) / response s
def density {m : ℕ} (s x : ℝ) (z : D m) : ℝ := height s x * kernel s (exponent m - 1) z

theorem mass_identity (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ z : D m, kernel s (exponent m - 1) z ∂uniformSphere (m+1)) =
      response s - s * (response s / (((m+1:ℕ):ℝ)*(1+s))) := by
  let μ := uniformSphere (m+1)
  let q := kernel (m := m) s (exponent m-1)
  have hq : Continuous q := kernel_cont hs.le _
  have hint : Integrable q μ := hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun z : D m => u z * q z) μ :=
    (((by unfold u; fun_prop : Continuous (u (m:=m)))).mul hq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit (z : D m) : kernel s (exponent m) z = q z + s * (u z * q z) := by
    have hp : 0 < 1+s*u z := by linarith [mul_nonneg hs.le (u_bounds z).1]
    dsimp only [q,kernel]
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  have h := transform m hs.le
  simp_rw [hsplit] at h
  change (∫ z, q z + s * (u z * q z) ∂μ) = response s at h
  rw [integral_add hint (hi.const_mul _), integral_const_mul] at h
  have h₁ : (∫ z, u z * q z ∂μ) = _ := differentiated_transform m hs
  rw [h₁] at h
  linarith

theorem density_masses (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    let s := axisScale m x
    (∫ z : D m, density s x z ∂uniformSphere (m+1)) = 1 ∧
    (∫ z : D m, density s x z * u z ∂uniformSphere (m+1)) = x / (m+1) := by
  let s := axisScale m x
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < s := div_pos (mul_pos (by positivity) (sub_pos.mpr hx1)) (mul_pos hm0 hx)
  have hp : 0 < response s := Real.rpow_pos_of_pos (by linarith) _
  have hn : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hs1 : 0 < 1+s := by linarith
  have eqs : s * ((m:ℝ)*x) = ((m:ℝ)+1)*(1-x) := div_mul_cancel₀ _ (mul_pos hm0 hx).ne'
  change _ ∧ _
  constructor
  · change (∫ z : D m, height s x * kernel s (exponent m-1) z ∂uniformSphere (m+1)) = 1
    rw [integral_const_mul, mass_identity m hs, height, Nat.cast_succ]
    field_simp [hp.ne', hn.ne', hs1.ne']
    nlinarith [eqs]
  · have eq (z : D m) : density s x z * u z =
        height s x * (u z * kernel s (exponent m-1) z) := by unfold density; ring
    change (∫ z : D m, density s x z * u z ∂uniformSphere (m+1)) = _
    simp_rw [eq]
    rw [integral_const_mul, differentiated_transform m hs, height, Nat.cast_succ]
    field_simp [hp.ne', hn.ne', hs1.ne']

/-- A density depending only on the squared axial coordinate kills all mixed
moments by coordinate sign changes; permutations fixing the axis equalize
the remaining diagonal entries. Normalization supplies their common value. -/
theorem feasible_axial (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    let s := axisScale m x
    Moments.Feasible (uniformSphere (m+1)) (fun z i => coord i z)
      (Matrix.diagonal fun i => Spectrum.values m x i / ((m:ℝ)+1))
      (height s x).toNNReal (density s x) := by
  let s := axisScale m x
  let f := density (m := m) s x
  let μ := uniformSphere (m+1)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 0 < s := div_pos (mul_pos (by positivity) (sub_pos.mpr hx1)) (mul_pos hm0 hx)
  have hresp : 0 < response s := Real.rpow_pos_of_pos (by linarith) _
  have hh : 0 < height s x := div_pos (mul_pos hx (by linarith)) hresp
  have hc : Continuous f := continuous_const.mul (kernel_cont hs.le _)
  have hi : Integrable f μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M := fun i j : Fin (m+1) => ∫ z, f z * coord i z * coord j z ∂μ
  have hc₂ (i j : Fin (m+1)) : Continuous (fun z => f z * coord i z * coord j z) :=
    (hc.mul (coord_continuous i)).mul (coord_continuous j)
  have hi₂ (i j : Fin (m+1)) := (hc₂ i j).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  obtain ⟨hmass, hfirst⟩ := density_masses m hm hx hx1
  have h0 : M 0 0 = x/((m:ℝ)+1) := by
    simpa only [M,μ,f,s,u, sq, mul_assoc] using hfirst
  refine ⟨hi, Eventually.of_forall (fun z => ?_), hmass, ?_⟩
  · have hb : 1 ≤ 1+s*u z := by linarith [mul_nonneg hs.le (u_bounds z).1]
    have hkp : 0 ≤ kernel s (exponent m-1) z := Real.rpow_nonneg (by linarith) _
    have hkm : kernel s (exponent m-1) z ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb (by unfold exponent; push_cast; linarith)
    change 0 ≤ height s x * _ ∧ height s x * _ ≤ ((height s x).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hh.le]
    exact ⟨mul_nonneg hh.le hkp, (mul_le_mul_of_nonneg_left hkm hh.le).trans_eq (mul_one _)⟩
  · intro i j
    refine ⟨hi₂ i j, ?_⟩
    change M i j = _
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      by_cases hi0 : i = 0
      · simpa [hi0,Spectrum.values] using h0
      · have hequal (k : Fin (m+1)) (hk : k ≠ 0) : M k k = M i i := by
          let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
          have ef (z : D m) : f (rotate e z) = f z := by
            have hfix : coord 0 (rotate e z) = coord 0 z := by
              change z.val ((Equiv.swap i k).symm 0) = z.val 0
              simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi0) (Ne.symm hk)]
            simp only [f,density,kernel,u,hfix]
          have ee (z : D m) : coord i (rotate e z) = coord k z := by
            change z.val ((Equiv.swap i k).symm i) = z.val k
            simp
          have h := uniformSphere_rotationInvariant e _ (hc₂ i i)
          simpa only [ef, ee, M,μ] using h
        have hsum : (∑ i, M i i) = 1 := by
          rw [← hmass]
          change (∑ i, ∫ z, f z * coord i z * coord i z ∂μ) = ∫ z, f z ∂μ
          rw [← integral_finsetSum _ (fun j _ => hi₂ j j)]
          apply integral_congr_ae
          apply Eventually.of_forall
          intro z
          simp only [mul_assoc, ← sq, ← Finset.mul_sum, coord_sq_sum, mul_one]
        rw [Fin.sum_univ_succ, h0] at hsum
        simp only [hequal _ (Fin.succ_ne_zero _), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at hsum
        rw [Spectrum.values, ite_eq_right hi0, Spectrum.bulk]
        field_simp [hm0.ne', show (m:ℝ)+1 ≠ 0 by positivity] at hsum ⊢
        linarith
    · rw [Matrix.diagonal_apply_ne _ hij]
      let flip (k : Fin (m+1)) : ℝ ≃ₗᵢ[ℝ] ℝ :=
        if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
      let e := LinearIsometryEquiv.piLpCongrRight 2 flip
      have e0 (z : D m) : u (rotate e z) = u z := by
        change (flip 0 (coord 0 z))^2 = _
        by_cases h : (0 : Fin (m+1)) = i <;> simp [flip,h,u]
      have ef (z : D m) : f (rotate e z) = f z := by simp only [f,density,kernel,e0]
      have ei (z : D m) : coord i (rotate e z) = - coord i z := by
        change flip i (coord i z) = _
        simp [flip]
      have ej (z : D m) : coord j (rotate e z) = coord j z := by
        change flip j (coord j z) = _
        simp [flip, Ne.symm hij]
      have H := uniformSphere_rotationInvariant e _ (hc₂ i j)
      simp only [ef,ei,ej,mul_neg,neg_mul,integral_neg] at H
      dsimp [M,μ]
      linarith

/-- The cap of the one-outlier moment problem, with unit nuclear norm. -/
def axialCap (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  Moments.cap (uniformSphere (m+1)) (fun z i => coord i z)
    (Matrix.diagonal fun i => Spectrum.values m x i / ((m:ℝ)+1))

theorem height_bound (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    height (axisScale m x) x ≤ 4 / Real.sqrt x := by
  let s := axisScale m x
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 0 < s := div_pos (mul_pos (by positivity) (sub_pos.mpr hx1)) (mul_pos hm0 hx)
  have hp : 0 < 1+s := by linarith
  have eqs : s * ((m:ℝ)*x) = ((m:ℝ)+1)*(1-x) := div_mul_cancel₀ _ (mul_pos hm0 hx).ne'
  have hsmall : x*(1+s) ≤ 2 := by
    apply (mul_le_mul_iff_left₀ hm0).mp
    nlinarith [eqs]
  have hsq := Real.sq_sqrt (mul_pos hx hp).le
  have hroot : Real.sqrt (x*(1+s)) ≤ 2 := by nlinarith [Real.sqrt_nonneg (x*(1+s))]
  change height s x ≤ _
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hx)).mpr
  unfold height response
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, div_inv_eq_mul]
  calc
    _ = (x*(1+s)) * Real.sqrt (x*(1+s)) := by rw [Real.sqrt_mul hx.le]; ring
    _ ≤ 2*2 := mul_le_mul hsmall hroot (Real.sqrt_nonneg _) (by norm_num)
    _ = 4 := by norm_num

theorem axial_cap_bounds (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ENNReal.ofReal (1 / Real.sqrt (x * Spectrum.bulk m x ^ m)) ≤ axialCap m x ∧
    axialCap m x ≤ ENNReal.ofReal (4 / Real.sqrt x) := by
  let A := Matrix.diagonal (fun i => Spectrum.values m x i / ((m:ℝ)+1))
  have hprod : (∏ i, Spectrum.values m x i) = x * Spectrum.bulk m x ^ m := by
    rw [← Matrix.det_diagonal, Spectrum.det_diagonal_values]
  have hlow := DiagonalMoments.uniform_determinant_lower m (Spectrum.values m x)
    (Spectrum.values_pos m hm x hx hx1.le) A
    (fun i => by simp [A, Nat.cast_succ])
  rw [hprod] at hlow
  refine ⟨hlow, ?_⟩
  apply le_trans (b := (((height (axisScale m x) x).toNNReal : ℝ≥0) : ℝ≥0∞))
  · apply sInf_le
    exact ⟨_,_,rfl,feasible_axial m hm hx hx1⟩
  · exact ENNReal.ofReal_le_ofReal (height_bound m hm hx hx1)

/-- Exponential threshold law for the actual spherical cap, with eventual
finiteness derived from the explicit feasible density. No determinant
upper bound for general spectra is assumed. -/
theorem axial_cap_rate {γ : ℝ} (hγ : 0 < γ) :
    let x := fun m : ℕ => Real.exp (-γ*((m:ℝ)+1))
    (∀ᶠ m : ℕ in atTop, axialCap m (x m) ≠ ⊤ ∧ 0 < axialCap m (x m)) ∧
    Tendsto (fun m : ℕ => Real.log (axialCap m (x m)).toReal / ((m:ℝ)+1))
      atTop (𝓝 (γ/2)) := by
  let x := fun m : ℕ => Real.exp (-γ*((m:ℝ)+1))
  let K := fun m : ℕ => axialCap m (x m)
  have hx (m : ℕ) : 0 < x m := Real.exp_pos _
  have hx1 (m : ℕ) : x m < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) (by positivity))
  have hfin (m : ℕ) (hm : 0 < m) :
      K m ≠ ⊤ ∧ 0 < K m ∧ 1 / Real.sqrt (LogRate.detValue γ m) ≤ (K m).toReal ∧
      (K m).toReal ≤ 4 / Real.sqrt (x m) := by
    obtain ⟨hlo,hhi⟩ := axial_cap_bounds m hm (hx m) (hx1 m)
    have hpos : 0 < Spectrum.bulk m (x m) := by
      unfold Spectrum.bulk
      exact div_pos (by linarith [hx1 m, (show (0:ℝ) < m by exact_mod_cast hm)]) (by positivity)
    have hd : 0 < x m * Spectrum.bulk m (x m)^m := mul_pos (hx m) (pow_pos hpos _)
    have hl : 0 < 1 / Real.sqrt (x m * Spectrum.bulk m (x m)^m) := by positivity
    have htop : K m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
    refine ⟨htop, (ENNReal.ofReal_pos.mpr hl).trans_le hlo, ?_, ?_⟩
    · have h := ENNReal.toReal_mono htop hlo
      rw [ENNReal.toReal_ofReal hl.le] at h
      exact h
    · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
  refine ⟨(eventually_gt_atTop 0).mono (fun m hm => ⟨(hfin m hm).1,(hfin m hm).2.1⟩), ?_⟩
  have hmain := LogRate.tendsto_negLog_detValue hγ.le
  have hcorr := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hupper : Tendsto (fun m : ℕ => γ/2 + Real.log 4 * (1 / ((m:ℝ)+1))) atTop (𝓝 (γ/2)) := by
    simpa using (tendsto_const_nhds (x := γ/2)).add (hcorr.const_mul (Real.log 4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    obtain ⟨_, _, hlo, _⟩ := hfin m hm
    have hb : 0 < Spectrum.bulk m (x m) := by
      unfold Spectrum.bulk
      exact div_pos (by linarith [hx1 m, (show (0:ℝ) < m by exact_mod_cast hm)]) (by positivity)
    have hd : 0 < LogRate.detValue γ m := mul_pos (hx m) (pow_pos hb _)
    have H := Real.log_le_log (by positivity : 0 < 1 / Real.sqrt (LogRate.detValue γ m)) hlo
    rw [one_div, Real.log_inv, Real.log_sqrt hd.le] at H
    calc
      _ = (-(Real.log (LogRate.detValue γ m) / 2)) / ((m:ℝ)+1) := by rw [← neg_div, div_div]
      _ ≤ _ := div_le_div_of_nonneg_right H (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    obtain ⟨htop,hp,_,hhi⟩ := hfin m hm
    have H := Real.log_le_log (ENNReal.toReal_pos hp.ne' htop) hhi
    rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr (hx m)).ne', Real.log_sqrt (hx m).le] at H
    change _ ≤ Real.log 4 - Real.log (Real.exp (-γ*((m:ℝ)+1))) / 2 at H
    rw [Real.log_exp] at H
    apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
    calc
      _ ≤ _ := H
      _ = _ := by field_simp [show (m:ℝ)+1 ≠ 0 by positivity]; ring

end
end MuonOutlier.OutlierThreshold
