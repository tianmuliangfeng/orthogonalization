import MuonOutlier.DeterminantUpperSpectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two illustrative spectral identities in §3. -/
namespace MuonOutlier.GeometryExamples
open Set Real Matrix MeasureTheory
open scoped BigOperators
noncomputable section

/-- For the positive polar factor S, the geometric mean of its eigenvalues
and arithmetic mean trace(S)/n recover the determinant penalty exactly. -/
theorem determinant_means {n : ℕ} (hn : 0<n) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    let am := S.trace/(n:ℝ)
    let gm := (∏ i,hS.isHermitian.eigenvalues i)^((n:ℝ)⁻¹)
    1/sqrt ((((n:ℝ)/S.trace) • S).det) = (am/gm)^((n:ℝ)/2) := by
  have hN : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have htr : 0<S.trace := by
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    rw [hS.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_pos (fun i _ => hS.eigenvalues_pos i) Finset.univ_nonempty
  let d := ∏ i,hS.isHermitian.eigenvalues i
  have hd : 0<d := Finset.prod_pos (fun i _ => hS.eigenvalues_pos i)
  have hid : S.det=d := hS.isHermitian.det_eq_prod_eigenvalues
  have hscale := div_pos hN htr
  change 1/sqrt ((((n:ℝ)/S.trace) • S).det) =
    ((S.trace/(n:ℝ))/(d^((n:ℝ)⁻¹)))^((n:ℝ)/2)
  rw [Matrix.det_smul,Fintype.card_fin,hid]
  apply log_injOn_pos (one_div_pos.mpr (sqrt_pos.mpr (mul_pos (pow_pos hscale _) hd)))
    (rpow_pos_of_pos (div_pos (div_pos htr hN) (rpow_pos_of_pos hd _)) _)
  rw [log_div one_ne_zero (sqrt_pos.mpr (mul_pos (pow_pos hscale _) hd)).ne',log_one,
    log_sqrt (mul_nonneg (pow_nonneg hscale.le _) hd.le),log_mul (pow_pos hscale _).ne' hd.ne',
    log_pow,log_div hN.ne' htr.ne',log_rpow (div_pos (div_pos htr hN) (rpow_pos_of_pos hd _)),
    log_div (div_pos htr hN).ne' (rpow_pos_of_pos hd _).ne',log_div htr.ne' hN.ne',log_rpow hd]
  field_simp [hN.ne']
  ring

/-- Evaluate the actual centered halfspace for the (3/4,1/4) target and
first-coordinate projector at the circle point (cos φ,sin φ). -/
theorem circle_halfspace (φ : ℝ) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3/4,1/4]
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1,0]
    let v : Fin 2→ℝ := ![cos φ,sin φ]
    0 ≤ dotProduct v ((D - (D*C).trace • 1) *ᵥ v) ↔ 3/4 ≤ cos φ^2 := by
  dsimp only
  norm_num [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.diagonal_apply, Matrix.one_apply]
  constructor <;> intro h <;> nlinarith [cos_sq_add_sin_sq φ]

/-- With any angular law for which the halfspace has positive probability,
conditioning gives first-coordinate energy at least the target mass. -/
theorem conditioned_circle_energy (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hp : 0<μ.real {φ : ℝ | 3/4 ≤ cos φ^2}) :
    let E := {φ : ℝ | 3/4 ≤ cos φ^2}
    3/4 ≤ (∫ φ in E, cos φ^2 ∂μ)/μ.real E := by
  let E := {φ : ℝ | 3/4 ≤ cos φ^2}
  have hI : Integrable (fun φ:ℝ=>cos φ^2) μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun φ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [cos_sq_add_sin_sq φ,sq_nonneg (sin φ)])
  have h := setIntegral_mono_on (μ:=μ) (integrable_const (3/4:ℝ)).integrableOn
    hI.integrableOn (s:=E) (by dsimp [E]; measurability) (fun _ h=>h)
  rw [setIntegral_const,smul_eq_mul] at h
  exact (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans h)

end
end MuonOutlier.GeometryExamples
