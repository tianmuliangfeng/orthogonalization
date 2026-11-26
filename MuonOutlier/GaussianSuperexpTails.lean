import MuonOutlier.MatrixBlockObjective
import MuonOutlier.GammaSums
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! One-coordinate lower tails and tilted full-radius hinge bounds for G.4. -/
namespace MuonOutlier.GaussianSuperexp
open MeasureTheory ProbabilityTheory Set Filter MatrixBlockObjective Real WithLp
open scoped ENNReal BigOperators Topology
noncomputable section

abbrev InputN (n : ℕ) := Input (Fin n)
def law (n : ℕ) := stdGaussian (InputN n)
instance (n : ℕ) : IsProbabilityMeasure (law n) := by unfold law; infer_instance

theorem coordinate_law {n : ℕ} (i : Fin n) : (law n).map (fun x => x i) = gaussianReal 0 1 := by
  rw [law,← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq

theorem square_radius_law {n : ℕ} (hn : 0<n) :
    (law n).map (fun x => ‖x‖^2) = gammaMeasure ((n:ℝ)/2) (1/2) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [law,← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have h := GammaSums.sum_standard_normal_squares (Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (fun i (x : Fin n → ℝ) => x i) (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X:=fun _ : Fin n => id) (fun _ => aemeasurable_id))
    (fun i => (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq)
  simpa [Function.comp_def,EuclideanSpace.real_norm_sq_eq] using h

def tiltCost (u : ℝ) := Real.log ((1/2)/(1/2-u))/2

theorem square_radius_exp {n : ℕ} (hn : 0<n) {u : ℝ} (hu : u<1/2) :
    (∫ x, Real.exp (u*‖x‖^2) ∂law n) = Real.exp ((n:ℝ)*tiltCost u) := by
  change mgf (fun x => ‖x‖^2) (law n) u = _
  rw [← mgf_id_map (by fun_prop),square_radius_law hn,GammaSums.gamma_mgf (half_pos (Nat.cast_pos.mpr hn))
    (by norm_num) hu]
  congr 1
  unfold tiltCost
  ring

def normalConstant : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem normalConstant_pos : 0 < normalConstant := by unfold normalConstant; positivity

/-- A unit interval suffices to lower-bound one Gaussian coordinate tail
at thresholds of order √(n bₙ). -/
theorem gaussian_interval_lower (k : ℝ) (hk : 0 ≤ k) :
    normalConstant * Real.exp (-(k+1)^2/2) ≤ (gaussianReal 0 1).real (Icc k (k+1)) := by
  let c := normalConstant * Real.exp (-(k+1)^2/2)
  have hp (x : ℝ) (hx : x ∈ Icc k (k+1)) : c ≤ gaussianPDFReal 0 1 x := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,sq] 
    change normalConstant * Real.exp (-(k+1)^2/2) ≤ normalConstant * Real.exp (-(x*x)/2)
    apply mul_le_mul_of_nonneg_left _ normalConstant_pos.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ k+1+x by linarith [hx.1])]
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (v:=1) one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc (fun _ _ => gaussianPDFReal_nonneg _ _ _))]
  have h := integral_mono_ae (integrable_const (μ:=volume.restrict (Icc k (k+1))) c)
    (integrable_gaussianPDFReal 0 1).restrict
    ((ae_restrict_mem measurableSet_Icc).mono hp)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith)] at h
  linarith

/-- At all widths n≥1, exponentially tilt the full squared radius at
two fixed rates below 1/2. This bounds the expected hinge itself. -/
theorem polar_hinge_upper {n : ℕ} (hn : 0<n) {t lam u : ℝ}
    (ht : 0<t) (hlam : 0<lam) (hlu : lam<u) (hu : u<1/2) :
    (∫ g, hinge (1/Real.sqrt n) (t*‖g‖) ∂law n) ≤
      t * (1+(u-lam)⁻¹) * Real.exp ((n:ℝ)*tiltCost u - lam*(n:ℝ)/t^2) := by
  let d := u-lam
  have hd : 0<d := sub_pos.mpr hlu
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt n := (Real.one_le_sqrt).mpr hn'
  have hspos : 0<Real.sqrt n := zero_lt_one.trans_le hs
  let K := t * (1+d⁻¹) * Real.exp (-lam*(n:ℝ)/t^2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hi_exp : Integrable (fun g : InputN n => Real.exp (u*‖g‖^2)) (law n) :=
    Integrable.of_integral_ne_zero ((square_radius_exp hn hu).trans_ne (Real.exp_pos _).ne')
  have hi : Integrable (fun g : InputN n => hinge (1/Real.sqrt n) (t*‖g‖)) (law n) := by
    apply ((IsGaussian.integrable_id (μ := stdGaussian (InputN n))).norm.const_mul t
      |>.const_mul (1/Real.sqrt n) |>.sub (integrable_const 1) |>.sup (integrable_const 0))
  have hp (g : InputN n) : hinge (1/Real.sqrt n) (t*‖g‖) ≤ K*Real.exp (u*‖g‖^2) := by
    by_cases hg : Real.sqrt n ≤ t*‖g‖
    · have ha : (n:ℝ)/t^2 ≤ ‖g‖^2 := by
        rw [div_le_iff₀ (sq_pos_of_pos ht)]
        nlinarith [mul_self_le_mul_self hspos.le hg,Real.sq_sqrt (Nat.cast_nonneg n)]
      have htail : 1 ≤ Real.exp (lam*(‖g‖^2-(n:ℝ)/t^2)) :=
        Real.one_le_exp (mul_nonneg hlam.le (sub_nonneg.mpr ha))
      have hnm : ‖g‖ ≤ (1+d⁻¹)*Real.exp (d*‖g‖^2) := by
        have hz := Real.add_one_le_exp (d*‖g‖^2)
        have exp1 := Real.one_le_exp (mul_nonneg hd.le (sq_nonneg ‖g‖))
        have hpoly : d*‖g‖ ≤ d*(1+‖g‖^2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖g‖-1/2)]) hd.le
        rw [← mul_le_mul_iff_right₀ hd]
        field_simp [hd.ne']
        nlinarith [mul_le_mul_of_nonneg_left exp1 hd.le]
      have hb : hinge (1/Real.sqrt n) (t*‖g‖) ≤ t*‖g‖ := by
        apply max_le
        · have ha : 1/Real.sqrt n ≤ 1 := (div_le_one hspos).mpr hs
          nlinarith [mul_le_mul_of_nonneg_right ha (mul_nonneg ht.le (norm_nonneg g))]
        · positivity
      apply hb.trans
      calc
        t*‖g‖ ≤ t*((1+d⁻¹)*Real.exp (d*‖g‖^2))*Real.exp (lam*(‖g‖^2-(n:ℝ)/t^2)) := by
          calc _ ≤ t*((1+d⁻¹)*Real.exp (d*‖g‖^2)) := mul_le_mul_of_nonneg_left hnm ht.le
               _ ≤ _ := le_mul_of_one_le_right (by positivity) htail
        _ = K*Real.exp (u*‖g‖^2) := by
          dsimp [K]
          rw [show t*((1+d⁻¹)*Real.exp (d*‖g‖^2))*Real.exp (lam*(‖g‖^2-(n:ℝ)/t^2)) =
            t*(1+d⁻¹)*(Real.exp (d*‖g‖^2)*Real.exp (lam*(‖g‖^2-(n:ℝ)/t^2))) by ring,
            ← Real.exp_add,show d*‖g‖^2+lam*(‖g‖^2-(n:ℝ)/t^2) =
              (-lam*n/t^2)+(u*‖g‖^2) by dsimp [d]; ring,Real.exp_add]
          ring
    · have h : (1/Real.sqrt n)*(t*‖g‖) ≤ 1 := by
        rw [one_div,← div_eq_inv_mul,div_le_one hspos]
        exact (le_of_lt (lt_of_not_ge hg))
      rw [hinge,max_eq_right (sub_nonpos.mpr h)]
      positivity
  have h := integral_mono hi (hi_exp.const_mul K) hp
  rw [integral_const_mul,square_radius_exp hn hu] at h
  convert h using 1
  unfold K
  rw [show (n:ℝ)*tiltCost u-lam*n/t^2 = (n:ℝ)*tiltCost u+(-lam*n/t^2) by ring,Real.exp_add]
  dsimp [d]
  ring

end
end MuonOutlier.GaussianSuperexp

