import MuonOutlier.DeterminantUpperSpectral

/-! The bounded-condition-number corollary following Theorem B.2. -/
namespace MuonOutlier.DeterminantUpper
open Real SphereGain
open scoped Matrix.Norms.Frobenius BigOperators
noncomputable section

/-- Uniform finite-dimensional form of the Oκ(1/√n) logarithmic remainder.
The condition is imposed directly on the ratio of the largest and smallest
eigenvalues of the positive definite, trace-one input matrix. -/
theorem conditioned_log_rate {m : ℕ} (C : Mat m) (hC : C.PosDef) (htr : C.trace=1)
    {κ : ℝ} (hcond : (Finset.univ.sup' Finset.univ_nonempty hC.isHermitian.eigenvalues) /
      (Finset.univ.inf' Finset.univ_nonempty hC.isHermitian.eigenvalues) ≤ κ) :
    let N := ((m+1:ℕ):ℝ)
    let K := (Moments.cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C).toReal
    ‖N • C-1‖ ≤ κ*sqrt N ∧
      |log K / N + (∑ i,log (N*hC.isHermitian.eigenvalues i))/(2*N)|
        ≤ (log 120+sqrt 60*κ)/sqrt N := by
  let N := ((m+1:ℕ):ℝ)
  let ev := hC.isHermitian.eigenvalues
  let t (i : Fin (m+1)) := N*ev i
  let lo := Finset.univ.inf' Finset.univ_nonempty ev
  let hi := Finset.univ.sup' Finset.univ_nonempty ev
  have hlo : 0<lo := (Finset.lt_inf'_iff _).mpr (fun i _=>hC.eigenvalues_pos i)
  have lolo (i : Fin (m+1)) : lo ≤ ev i := Finset.inf'_le ev (Finset.mem_univ i)
  have hihi (i : Fin (m+1)) : ev i ≤ hi := Finset.le_sup' ev (Finset.mem_univ i)
  have hk : 1≤κ := (one_le_div hlo).mpr ((lolo 0).trans (hihi 0)) |>.trans hcond
  have hpair (i j : Fin (m+1)) : ev i ≤ κ*ev j :=
    (hihi i).trans (((div_le_iff₀ hlo).mp hcond).trans (mul_le_mul_of_nonneg_left (lolo j) (by linarith)))
  have htrace : ∑ i, ev i=1 := by
    change (∑ i, hC.isHermitian.eigenvalues i) = 1
    simpa using hC.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr
  have hN1 : 1≤N := by dsimp only [N]; exact_mod_cast (show 1≤m+1 by omega)
  have hN : 0<N := zero_lt_one.trans_le hN1
  have htop (i : Fin (m+1)) : t i ≤ κ := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpair i j)
    rw [← Finset.mul_sum,htrace,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact hh
  have hpos i : 0<t i := mul_pos hN (hC.eigenvalues_pos i)
  have hsq (i : Fin (m+1)) : (t i-1)^2 ≤ κ^2 := by
    rw [←sq_abs (t i-1)]
    exact (sq_le_sq₀ (abs_nonneg _) (zero_le_one.trans hk)).mpr (abs_le.mpr
      ⟨by linarith [hpos i], by linarith [htop i]⟩)
  have hF : ‖N • C-1‖ ≤ κ*sqrt N := by
    rw [← frobenius_eigen_deviation]
    change sqrt (∑ i,(t i-1)^2) ≤ _
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsq i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    calc
      _ ≤ sqrt (N*κ^2) := sqrt_le_sqrt h
      _ = _ := by rw [sqrt_mul hN.le,sqrt_sq (zero_le_one.trans hk),mul_comm]
  have hdet : (N • C).det = ∏ i,t i := by
    simp [t,ev,N,hC.isHermitian.det_eq_prod_eigenvalues,Finset.prod_mul_distrib]
  obtain ⟨hl,hu⟩ := posDef_log_bounds C hC htr
  let K := (Moments.cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C).toReal
  let S := ∑ i,log (t i)
  have hid : log (N • C).det = S := by rw [hdet,log_prod (fun i _=>(hpos i).ne')]
  change 0 ≤ log K + 1/2*log (N • C).det at hl
  change log K + 1/2*log (N • C).det ≤ log 120+sqrt 60*‖N • C-1‖ at hu
  rw [hid] at hl hu
  refine ⟨hF,?_⟩
  change |log K/N + S/(2*N)| ≤ _
  rw [show log K/N + S/(2*N)=(log K+1/2*S)/N by ring,abs_of_nonneg (div_nonneg hl hN.le)]
  have hu' : log K + 1/2*S ≤ (log 120+sqrt 60*κ)*sqrt N := calc
    _ ≤ log 120+sqrt 60*(κ*sqrt N) := hu.trans (by gcongr)
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_left (one_le_sqrt.mpr hN1) (log_nonneg (by norm_num : (1:ℝ)≤120))
      linarith
  calc
    _ ≤ ((log 120+sqrt 60*κ)*sqrt N)/N := div_le_div_of_nonneg_right hu' hN.le
    _ = _ := by
      rw [div_eq_div_iff hN.ne' (sqrt_pos.mpr hN).ne',mul_assoc,←sq,sq_sqrt hN.le]

end
end MuonOutlier.DeterminantUpper
