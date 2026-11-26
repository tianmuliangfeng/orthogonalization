import MuonOutlier.OutlierThreshold

/-! The critical slope in the original, unrestricted fixed-gradient
hinge objective, for the spectrum with one exceptional singular value. -/
namespace MuonOutlier.OutlierOptimality
open MeasureTheory Filter SphereGain OutlierThreshold
open scoped Topology NNReal ENNReal
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def optimal {n : ℕ} (a : Fin n → ℝ) (P : Fin n → F) (B : ℝ) : Prop :=
  ∀ Q : Fin n → F, gain (uniformSphere n) B (fun i => a i • P i) Q ≤
    gain (uniformSphere n) B (fun i => a i • P i) P

def critical {n : ℕ} (a : Fin n → ℝ) (P : Fin n → F) : ℝ :=
  sInf {B : ℝ | 0 ≤ B ∧ optimal a P B}

theorem polar_gain {n : ℕ} [NeZero n] (a : Fin n → ℝ) (hs : ∑ i, a i = n)
    (P : Fin n → F) (hP : Orthonormal ℝ P) (B : ℝ) :
    gain (uniformSphere n) B (fun i => a i • P i) P = 1 := by
  simpa using polar_ray_gain (uniformSphere n) (Nat.pos_of_ne_zero (NeZero.ne n)) P hP a hs B 1
    zero_le_one

/-- The normalized second-moment identity turns the integral of the pairing
with the polar image into the Frobenius linear gain for every competitor. -/
theorem optimal_of_feasible {n : ℕ} [NeZero n] (a : Fin n → ℝ) (hs : ∑ i, a i = n)
    (P : Fin n → F) (hP : Orthonormal ℝ P) {K : ℝ≥0} {f : Direction n → ℝ}
    (hf : Moments.Feasible (uniformSphere n) (fun z i => coord i z)
      (Matrix.diagonal fun i => a i / n) K f) {B : ℝ} (hKB : (K:ℝ) ≤ B) :
    optimal a P B := by
  let μ := uniformSphere n
  intro Q
  have hexp (z : Direction n) : f z * inner ℝ (action P z) (action Q z) =
      ∑ i, ∑ j, f z * coord i z * coord j z * inner ℝ (P i) (Q j) := by
    unfold action
    rw [sum_inner]
    simp [inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  have hterm i j := (hf.2.2.2 i j).1.mul_const (inner ℝ (P i) (Q j))
  have hint : Integrable (fun z => f z * inner ℝ (action P z) (action Q z)) μ := by
    simp_rw [hexp]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))
  have he : (∫ z, f z * inner ℝ (action P z) (action Q z) ∂μ) =
      (∑ i, inner ℝ (a i • P i) (Q i)) / n := by
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hterm _ j), integral_mul_const]
    change (∑ i, ∑ j, (∫ z, f z * coord i z * coord j z ∂uniformSphere n) * _) = _
    simp_rw [fun i j => (hf.2.2.2 i j).2]
    simp [Matrix.diagonal, real_inner_smul_left, div_eq_mul_inv,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  let pay := fun z : Direction n => max (‖action Q z‖ - 1) 0
  have hp : Integrable pay μ :=
    (show Continuous pay by unfold pay; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have point : ∀ᵐ z ∂μ, f z * inner ℝ (action P z) (action Q z) - B * pay z ≤ f z := by
    filter_upwards [hf.2.1] with z hz
    have hit := real_inner_le_norm (action P z) (action Q z)
    rw [frame_action_norm P hP, one_mul] at hit
    have hb := capped_hinge (r := ‖action Q z‖) hz.1 (hz.2.trans hKB)
    dsimp only [pay]
    linarith only [hb, mul_le_mul_of_nonneg_left hit hz.1]
  have h := integral_mono_ae (hint.sub (hp.const_mul B)) hf.1 point
  change (∫ z, f z * inner ℝ (action P z) (action Q z) - B * pay z ∂μ) ≤ _ at h
  rw [integral_sub hint (hp.const_mul B), integral_const_mul, he, hf.2.2.1] at h
  rw [polar_gain a hs P hP]
  exact h

theorem axial_optimal_at_height (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) {B : ℝ}
    (hB : 4 / Real.sqrt x ≤ B) :
    optimal (Spectrum.values m x) P B := by
  have hf := feasible_axial m hm hx hx1
  apply optimal_of_feasible _ (by simpa using Spectrum.sum_values m hm x) P hP
    (by simpa only [Nat.cast_succ] using hf)
  have hp : 0 < 4 / Real.sqrt x := by positivity
  have hk := height_bound m hm hx hx1
  exact (max_le hk hp.le).trans hB
/-- A competitor deletes the exceptional column and scales each bulk column by 1+b. -/
def trimmed {m : ℕ} (P : Fin (m+1) → F) (b : ℝ) (i : Fin (m+1)) : F :=
  (if i=0 then 0 else 1+b) • P i

theorem trimmed_sq {m : ℕ} (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) (b : ℝ) (z : D m) :
    ‖action (trimmed P b) z‖ ^ 2 = (1+b)^2 * (1-u z) := by
  change ‖action (fun i => (if i=0 then (0:ℝ) else 1+b) • P i) z‖^2 = _
  rw [frame_action_sq P hP, Fin.sum_univ_succ]
  have h := coord_sq_sum z
  rw [Fin.sum_univ_succ] at h
  simp [mul_pow, ← Finset.sum_mul]
  unfold u
  rw [show (∑ i : Fin m, coord i.succ z ^ 2) = 1 - coord 0 z ^ 2 by linarith]
  ring

theorem response_inv_le_sqrt {x : ℝ} (hx : 0 < x) : response x⁻¹ ≤ Real.sqrt x := by
  unfold response
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  field_simp
  linarith

/-- On the only inputs where the competitor can pay a penalty, the ellipsoid
kernel is at least exp(-3). Its exact mean therefore bounds the expected penalty. -/
theorem trimmed_cost (m : ℕ) (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) :
    let N := (m:ℝ)+1
    let b := 2*x/N
    (∫ z, max (‖action (trimmed P b) z‖ - 1) 0 ∂uniformSphere (m+1)) ≤
      b * Real.exp 3 * Real.sqrt x := by
  let N := (m:ℝ)+1
  let b := 2*x/N
  have hN : 4 ≤ N := by dsimp [N]; exact_mod_cast (show 4 ≤ m+1 by omega)
  have hN0 : 0 < N := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hbn : b*N=2*x := div_mul_cancel₀ _ hN0.ne'
  have hb1 : b ≤ 1 := by dsimp [b]; apply (div_le_iff₀ hN0).mpr; linarith
  let μ := uniformSphere (m+1)
  let r := fun z : D m => ‖action (trimmed P b) z‖
  let k := kernel (m:=m) x⁻¹ (exponent m)
  have hpts (z : D m) : max (r z - 1) 0 ≤ (b * Real.exp 3) * k z := by
    have hu := u_bounds z
    have hr : 0 ≤ r z := norm_nonneg _
    have hh : r z ^ 2 = (1+b)^2*(1-u z) := trimmed_sq P hP b z
    have hsz : r z ≤ 1+b := by
      nlinarith [mul_nonneg (sq_nonneg (1+b)) hu.1, sq_nonneg (r z - (1+b))]
    have hpos : 0 < 1+x⁻¹*u z := by linarith [mul_nonneg (inv_nonneg.mpr hx.le) hu.1]
    by_cases hr1 : r z ≤ 1
    · rw [max_eq_right (sub_nonpos.mpr hr1)]
      exact mul_nonneg (mul_nonneg hb.le (Real.exp_pos _).le) (Real.rpow_nonneg hpos.le _)
    · have hr1' := lt_of_not_ge hr1
      have hu' : u z ≤ 3*b := by
        have hsmall : 0 ≤ u z*((1+b)^2-1) := mul_nonneg hu.1 (by nlinarith)
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb1), mul_nonneg (sub_nonneg.mpr hr1'.le) hr]
      have hlog := Real.log_le_sub_one_of_pos hpos
      have hlogN : N*Real.log (1+x⁻¹*u z) ≤ 6 := by
        have huN := mul_le_mul_of_nonneg_right hu' hN0.le
        have hbnd : x⁻¹ * u z ≤ 6 / N := by
          rw [← div_eq_inv_mul, div_le_div_iff₀ hx hN0]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left
          (show Real.log (1+x⁻¹*u z) ≤ 6/N by linarith) hN0.le, div_mul_cancel₀ 6 hN0.ne']
      have hk1 : Real.exp (-3) ≤ k z := by
        rw [show k z = Real.exp (Real.log (1+x⁻¹*u z) * (-N/2)) by
          unfold k kernel exponent N; rw [Real.rpow_def_of_pos hpos]; congr 1; push_cast; ring]
        apply Real.exp_le_exp.mpr
        nlinarith
      rw [max_eq_left (sub_nonneg.mpr hr1'.le)]
      calc
        _ ≤ b := by linarith
        _ = (b*Real.exp 3)*Real.exp (-3) := by rw [Real.exp_neg]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hk1 (by positivity)
  have hc : Continuous (fun z => max (r z - 1) 0) := by unfold r; fun_prop
  have hk : Continuous k := kernel_cont (inv_nonneg.mpr hx.le) _
  have h := integral_mono (μ := μ) (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((hk.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _) hpts
  change (∫ z, max (r z-1) 0 ∂μ) ≤ ∫ z, (b*Real.exp 3)*k z ∂μ at h
  rw [integral_const_mul, transform m (inv_nonneg.mpr hx.le)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (response_inv_le_sqrt hx) (by positivity))

theorem critical_bounds (m : ℕ) (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) :
    (4*Real.exp 3)⁻¹ / Real.sqrt x ≤ critical (Spectrum.values m x) P ∧
    critical (Spectrum.values m x) P ≤ 4 / Real.sqrt x := by
  let N := (m:ℝ)+1
  let b := 2*x/N
  let a := Spectrum.values m x
  let μ := uniformSphere (m+1)
  have hN : 4 ≤ N := by dsimp [N]; exact_mod_cast (show 4 ≤ m+1 by omega)
  have hN0 : 0 < N := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hbn : b*N=2*x := div_mul_cancel₀ _ hN0.ne'
  have hm0 : 0 < m := by omega
  have hupper : 4/Real.sqrt x ∈ {B : ℝ | 0 ≤ B ∧ optimal a P B} :=
    ⟨by positivity, axial_optimal_at_height m hm0 hx hx1 P hP le_rfl⟩
  have lower (B : ℝ) (hB : 0 ≤ B ∧ optimal a P B) :
      (4*Real.exp 3)⁻¹ / Real.sqrt x ≤ B := by
    have hs := hB.2 (trimmed P b)
    rw [polar_gain a (by simpa [a] using Spectrum.sum_values m hm0 x) P hP] at hs
    have halg : (∑ i, inner ℝ (a i • P i) (trimmed P b i)) =
        (N-x)*(1+b) := by
      rw [Fin.sum_univ_succ]
      simp [trimmed, a, Spectrum.values, real_inner_smul_left, real_inner_smul_right,
        hP.norm_eq_one, nsmul_eq_mul]
      unfold Spectrum.bulk N
      field_simp [show (m:ℝ) ≠ 0 by positivity]
    let I := ∫ z, max (‖action (trimmed P b) z‖ - 1) 0 ∂μ
    change _ / ((m+1 : ℕ):ℝ) - B*I ≤ 1 at hs
    rw [halg,Nat.cast_succ] at hs
    change (N-x)*(1+b)/N - B*I ≤ 1 at hs
    have himp : b/4 ≤ B*I := by
      have hlow : 0 ≤ b*(N/4-x) := mul_nonneg hb.le (by linarith)
      have aux := (div_le_iff₀ hN0).mp (show (N-x)*(1+b)/N ≤ 1+B*I by linarith)
      exact (le_of_mul_le_mul_right (a := N) (by nlinarith [hbn]) hN0)
    have hsum := (mul_le_mul_of_nonneg_left (trimmed_cost m hm hx hx1 P hP) hB.1)
    change B*I ≤ B*(b*Real.exp 3*Real.sqrt x) at hsum
    have hcancel : (1/4:ℝ) ≤ B*Real.exp 3*Real.sqrt x := by
      apply (mul_le_mul_iff_left₀ hb).mp
      nlinarith [himp.trans hsum]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mpr
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < 4*Real.exp 3)).mpr
    linarith only [hcancel]
  refine ⟨le_csInf ⟨_,hupper⟩ (fun B h => lower B h), csInf_le ?_ hupper⟩
  exact ⟨_, fun B h => lower B h⟩

/-- Eq. (3), left, for the true one-step objective in any rectangular output
space with the specified orthonormal singular frame. -/
theorem critical_rate {Y : ℕ → Type*} [∀ m, NormedAddCommGroup (Y m)]
    [∀ m, InnerProductSpace ℝ (Y m)] (P : ∀ m, Fin (m+1) → Y m)
    (hP : ∀ m, Orthonormal ℝ (P m)) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun m : ℕ => Real.log (critical
      (Spectrum.values m (Real.exp (-γ*((m:ℝ)+1)))) (P m)) / ((m:ℝ)+1)) atTop (𝓝 (γ/2)) := by
  let L := (4*Real.exp 3)⁻¹
  have hL : 0 < L := by unfold L; positivity
  have squeeze (A : ℝ) : Tendsto (fun m : ℕ => γ/2 + Real.log A * (1/((m:ℝ)+1)))
      atTop (𝓝 (γ/2)) := by
    simpa using (tendsto_const_nhds (x := γ/2)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log A))
  have both : ∀ᶠ m : ℕ in atTop,
      γ/2 + Real.log L *(1/((m:ℝ)+1)) ≤ Real.log (critical
        (Spectrum.values m (Real.exp (-γ*((m:ℝ)+1)))) (P m)) / ((m:ℝ)+1) ∧
      Real.log (critical (Spectrum.values m (Real.exp (-γ*((m:ℝ)+1)))) (P m)) / ((m:ℝ)+1)
        ≤ γ/2 + Real.log 4 *(1/((m:ℝ)+1)) := by
    filter_upwards [eventually_ge_atTop 3] with m hm
    let N := (m:ℝ)+1
    let x := Real.exp (-γ*N)
    have hN : 0 < N := by dsimp [N]; positivity
    have hx : 0 < x := Real.exp_pos _
    have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hN)
    obtain ⟨hl,hu⟩ := critical_bounds m hm hx hx1 (P m) (hP m)
    have hlow : 0 < L/Real.sqrt x := div_pos hL (Real.sqrt_pos.mpr hx)
    have a := Real.log_le_log hlow hl
    have b := Real.log_le_log (hlow.trans_le hl) hu
    have convert_log (A : ℝ) (hA : 0 < A) :
        Real.log (A/Real.sqrt x)/N = γ/2 + Real.log A * (1/N) := by
      rw [Real.log_div hA.ne' (Real.sqrt_pos.mpr hx).ne', Real.log_sqrt hx.le]
      dsimp only [x]
      rw [Real.log_exp]
      field_simp [hN.ne']
      ring
    exact ⟨(convert_log L hL).symm.trans_le (div_le_div_of_nonneg_right a hN.le),
      (div_le_div_of_nonneg_right b hN.le).trans_eq (convert_log 4 (by norm_num))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (squeeze L) (squeeze 4)
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

/-- The infimum used for the critical slope is attained whenever a successful
finite slope exists. The universal matrix test is an intersection of closed
sets because the gain of each fixed update is affine in the slope. -/
theorem critical_isLeast {n : ℕ} (a : Fin n → ℝ) (P : Fin n → F)
    (hne : ∃ B, 0 ≤ B ∧ optimal a P B) :
    IsLeast {B : ℝ | 0 ≤ B ∧ optimal a P B} (critical a P) := by
  have hc (Q : Fin n → F) :
      Continuous (fun B => gain (uniformSphere n) B (fun i => a i • P i) Q) := by
    unfold gain
    fun_prop
  have hclosed : IsClosed {B : ℝ | optimal a P B} := by
    unfold optimal
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun Q => isClosed_le (hc Q) (hc P)
  have hcl : IsClosed {B : ℝ | 0 ≤ B ∧ optimal a P B} :=
    isClosed_Ici.inter hclosed
  have hbb : BddBelow {B : ℝ | 0 ≤ B ∧ optimal a P B} := ⟨0, fun B h => h.1⟩
  exact ⟨hcl.csInf_mem hne hbb, fun B h => csInf_le hbb h⟩

end
end MuonOutlier.OutlierOptimality
