import MuonOutlier.ModerateError

/-! The difference of the actual free and polar gains has the stated
current-width error at growing moderate budgets. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real MatchedMatrix GaussianDirection MatrixBlockObjective
open SpectralSequence SpectralMatrixLimit Filter Asymptotics
open scoped BigOperators Topology Asymptotics
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J]

def chosenLaw (sphere : Bool) (n : ℕ) : Measure (Input (Fin n)) :=
  if sphere then ambientSphere n else stdGaussian (Input (Fin n))

def chosenScale (sphere : Bool) (n : ℕ) : ℝ := if sphere then 1 else 1/sqrt n

set_option maxHeartbeats 1000000 in
/-- A single finite-width estimate, uniform in the mass vector and width
under a common positive lower bound on dimension fractions. -/
theorem current_gap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
    (sphere : Bool) (L : Layout J (m+1)) (P : Fin (m+1) → F) (hP : Orthonormal ℝ P)
    {δ B : ℝ} (hδ : 0<δ) (hθ : ∀ j, δ ≤ fraction L j) (hs : ∑ j, share L j=1)
    (hn4 : 4 ≤ ((m+1:ℕ):ℝ)) (hnδ : 4 ≤ δ*((m+1:ℕ):ℝ)) (hlog : 1 ≤ log B)
    (hBpos : 0<B) (hbudget : 2*(1+(sqrt δ)⁻¹) ≤ B) :
    let n := ((m+1:ℕ):ℝ); let C := coefficient L; let D := 1+(sqrt δ)⁻¹; let E := 2/δ + 2
    let V := free (chosenLaw sphere (m+1)) (chosenScale sphere (m+1)) B L P
    let W := polar (chosenLaw sphere (m+1)) (chosenScale sphere (m+1)) B L P
    |(V.toReal-W.toReal)-(C-1)| ≤ 2*(D*(2*D+2*E+2))*sqrt (log B/n) := by
  let n := ((m+1:ℕ):ℝ)
  let C := coefficient L
  let M := peak L
  let a := minMean L
  let μ := meanRadius (m+1)
  let ρ := if sphere then μ else 1
  let D := 1+(sqrt δ)⁻¹
  let E := 2/δ+2
  let u := sqrt (log B/n)
  let v := sqrt (2*log B/n)
  let w := sqrt (π/(2*n))
  let V := free (chosenLaw sphere (m+1)) (chosenScale sphere (m+1)) B L P
  let W := polar (chosenLaw sphere (m+1)) (chosenScale sphere (m+1)) B L P
  have hn : 0<n := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hB : 1<B := (Real.log_pos_iff hBpos.le).mp (by linarith)
  have hp := parameters_uniform L hδ hθ hs
  obtain ⟨hk,hC,hCD,hM,hMD,ha0⟩ := hp
  change 1-2/(δ*n) ≤ a at ha0
  have hD : 1 ≤ D := le_add_of_nonneg_right (inv_nonneg.mpr (sqrt_nonneg _))
  have hE : 0 ≤ E := by unfold E; positivity
  have hμ := chi_bounds (m+1) (Nat.succ_pos m)
  change 1-2/n ≤ μ ∧ μ ≤ 1 at hμ
  have ha : 1/2 ≤ a := by
    have h : 2/(δ*n) ≤ 1/2 := (div_le_iff₀ (mul_pos hδ hn)).mpr (by linarith)
    linarith
  have hμh : 1/2 ≤ μ := by 
    have h : 2/n ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
    linarith [hμ.1]
  have hρ1 : ρ ≤ 1 := by cases sphere <;> simp [ρ,hμ.2]
  have hu : 0 ≤ u := sqrt_nonneg _
  have hnu : 1/n ≤ u := by
    have hh : 1/n ≤ 1 := (div_le_one hn).mpr (by linarith)
    have h1 : 1/n ≤ log B/n := div_le_div_of_nonneg_right hlog hn.le
    have h2 : u^2 = log B/n := Real.sq_sqrt (div_nonneg (by linarith) hn.le)
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1/n by positivity)]
  have heμ : 1-μ ≤ E*u := by
    have h : 2/n ≤ 2*u := by linarith [show 2/n=2*(1/n) by ring]
    have hE' : 2 ≤ E := le_add_of_nonneg_left (div_nonneg (by norm_num) hδ.le)
    linarith [mul_le_mul_of_nonneg_right hE' hu,hμ.1]
  have heρ : 1-ρ ≤ E*u := by cases sphere <;> simp [ρ,heμ,mul_nonneg hE hu]
  have hea : 1-a ≤ E*u := by
    have h := mul_le_mul_of_nonneg_left hnu (by positivity : 0≤2/δ)
    have hE' : 2/δ ≤ E := le_add_of_nonneg_right (by norm_num)
    have hh : 2/(δ*n) = 2/δ*(1/n) := by ring
    linarith [mul_le_mul_of_nonneg_right hE' hu]
  have hv : v ≤ 2*u := by
    have h1 : v^2 = 2*log B/n := Real.sq_sqrt (div_nonneg (by linarith) hn.le)
    have h2 : u^2 = log B/n := Real.sq_sqrt (div_nonneg (by linarith) hn.le)
    nlinarith [show 2*log B/n = 2*(log B/n) by ring]
  have hw : w ≤ 2*u := by
    have h1 : w^2 = π/(2*n) := Real.sq_sqrt (by positivity)
    have h2 : u^2 = log B/n := Real.sq_sqrt (div_nonneg (by linarith) hn.le)
    have h' : π/(2*n) ≤ 4*(log B/n) := by
      field_simp
      linarith [Real.pi_lt_four]
    nlinarith
  have hgSup : C*ρ/a ≤ B := by
    apply le_trans _ hbudget
    apply (div_le_iff₀ (by linarith : 0<a)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hρ1 hC.le,mul_le_mul_of_nonneg_left ha (show 0≤2*D by linarith)]
  have hpSup : ρ/μ ≤ B := by
    apply le_trans _ hbudget
    apply (div_le_iff₀ (by linarith : 0<μ)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hμh (show 0≤2*D by linarith)]
  have HF : (((ρ*C-M*w)/(1+M*v):ℝ):EReal) ≤ V ∧ V ≤ ((C*ρ/a:ℝ):EReal) := by
    obtain ⟨gl,sl⟩ := free_lower L hk hs P hP hB
    obtain ⟨gu,su⟩ := free_upper L hk P hP (B:=B) hBpos.le
    cases sphere with
    | false => simp only [ρ,Bool.false_eq_true,ite_false,mul_one] at hgSup; exact ⟨by simpa [ρ,V,chosenLaw,chosenScale,C,M,v,w,n] using gl, by simpa [ρ,V,chosenLaw,chosenScale,C,a] using gu hgSup⟩
    | true => exact ⟨sl,su hgSup⟩
  have HP : (((ρ-w)/(1+v):ℝ):EReal) ≤ W ∧ W ≤ ((ρ/μ:ℝ):EReal) := by
    obtain ⟨gl,sl⟩ := polar_lower L hs P hP hB
    obtain ⟨gu,su⟩ := polar_upper L hs P hP B
    cases sphere with
    | false => exact ⟨gl,gu hpSup⟩
    | true =>
      exact ⟨sl, by simpa [ρ,div_self (by linarith : μ≠0),W,chosenLaw,chosenScale] using su hB.le⟩
  have dNon : 0 ≤ v := sqrt_nonneg _
  have eNon : 0 ≤ w := sqrt_nonneg _
  have hF := absolute_error (D:=D) (E:=E) hC.le hCD hρ1 ha hE hu (by linarith) heρ hea
    (mul_nonneg hM.le dNon) (by nlinarith [mul_le_mul_of_nonneg_left hv hM.le,mul_le_mul_of_nonneg_right hMD hu])
    (by nlinarith [mul_le_mul_of_nonneg_left hw hM.le,mul_le_mul_of_nonneg_right hMD hu]) HF.1 HF.2
  have hPerr := absolute_error (C:=1) (D:=D) (E:=E) (d:=v) (err:=w) (V:=W) zero_le_one hD hρ1 hμh hE hu (by linarith) heρ heμ dNon
    (by nlinarith [mul_le_mul_of_nonneg_right hD hu]) (by nlinarith [mul_le_mul_of_nonneg_right hD hu])
    (by simpa only [mul_one] using HP.1) (by simpa only [one_mul] using HP.2)
  change |(V.toReal-W.toReal)-(C-1)| ≤ _
  rw [show (V.toReal-W.toReal)-(C-1) = (V.toReal-C)-(W.toReal-1) by ring]
  change |(V.toReal-C)-(W.toReal-1)| ≤ 2*(D*(2*D+2*E+2))*u
  change |V.toReal-C| ≤ D*(2*D+2*E+2)*u at hF
  exact (abs_sub _ _).trans (by linarith)

end
end MuonOutlier.Moderate
