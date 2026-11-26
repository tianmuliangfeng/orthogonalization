import MuonOutlier.SpechtVertex

/-! A single high singular level at a fixed condition number has a uniform
density cap, in contrast to the interior two-block maximizers of B.4. -/
namespace MuonOutlier.Specht
open Set MeasureTheory Real Matrix UniformSlab SphereGain SphereRotation Moments QuadraticSmallBall
open scoped Matrix.Norms.Frobenius ENNReal
noncomputable section

theorem single_high {m : ℕ} (i : Fin (m+1)) {κ : ℝ} (hk : 1<κ) :
    let A := ({i}:Finset (Fin (m+1)))
    let C := diagonal (normalized (vertex κ A).val)
    let T := ((m+1:ℕ):ℝ) • C
    ‖T-1‖ ≤ κ-1 ∧ -(log T.det) ≤ κ-1 ∧
      cornerCap κ (vertex κ A) ≤ ENNReal.ofReal (200000*κ*exp ((κ-1)/2)) := by
  let A := ({i}:Finset (Fin (m+1)))
  let N := ((m+1:ℕ):ℝ)
  let δ := κ-1
  let p := δ/(N+δ)
  let C := diagonal (normalized (vertex κ A).val)
  let T := N • C
  have hn : 0<N := by dsimp [N];positivity
  have hd : 0<δ := sub_pos.mpr hk
  have hdN := add_pos hn hd
  have hp : p∈Ioo 0 1 := ⟨div_pos hd hdN,(div_lt_one hdN).mpr (by linarith)⟩
  have hA : A.card=1 := Finset.card_singleton _
  have hμ : mean κ (fraction A)=(N+δ)/N := by
    simp only [fraction,mean,hA,Nat.cast_one,←show (κ-1)=δ from rfl]
    change 1+δ*(1/N)=(N+δ)/N
    field_simp [hn.ne']
  have hCeq : C=profile A p := by
    apply congrArg diagonal
    funext j
    apply (mul_right_injective₀ hn.ne')
    change N*normalized (vertex κ A).val j=N*(levels A p j/N)
    rw [vertex_normalized hk.le,hμ]
    unfold levels p
    rw [hA]
    simp only [Nat.cast_one]
    change (if j∈A then κ else 1)/((N+δ)/N)=N*((1-δ/(N+δ)+(if j∈A then δ/(N+δ)*N/1 else 0))/N)
    split_ifs <;> field_simp [hn.ne',hdN.ne'] <;> dsimp [δ] <;> ring
  have hFs := profile_deviation A (by rw [hA]; decide) p hp
  change ‖N • profile A p-1‖^2=p^2*N*(N-A.card)/A.card at hFs
  rw [←hCeq,hA] at hFs
  push_cast at hFs
  have hpn : p*N≤δ := by
    change δ/(N+δ)*N≤δ
    rw [div_mul_eq_mul_div,div_le_iff₀ hdN]
    nlinarith [sq_nonneg δ]
  have hF : ‖T-1‖≤δ := by
    have hsq := mul_self_le_mul_self (mul_nonneg hp.1.le hn.le) hpn
    change ‖T-1‖^2=_ at hFs
    nlinarith [mul_nonneg (sq_nonneg p) hn.le]
  have hdet := vertex_logdet hk.le A
  change log T.det= -(N*exponent κ (fraction A)) at hdet
  have hm : 0<mean κ (fraction A) := hμ ▸ div_pos hdN hn
  have hlog := log_le_sub_one_of_pos hm
  rw [hμ] at hlog
  have he : N*((N+δ)/N-1)=δ := by field_simp [hn.ne'];ring
  have hδ : -(log T.det)≤δ := by
    rw [hdet,neg_neg,exponent]
    have hfrac : N*fraction A=1 := by change N*(A.card/N)=1;rw [hA];norm_num [hn.ne']
    rw [mul_sub, ←mul_assoc,hfrac,one_mul,hμ]
    linarith [mul_le_mul_of_nonneg_left hlog hn.le,log_nonneg hk.le]
  obtain ⟨hpd,htr,_⟩ := corner_admissible hk.le (vertex κ A)
  have hpdet : 0<T.det := (hpd.smul hn).det_pos
  have hlow : exp (-δ/2)≤sqrt T.det := by
    rw [←Real.exp_log (sqrt_pos.mpr hpdet),Real.log_sqrt hpdet.le]
    apply exp_le_exp.mpr
    linarith
  have hd' := sqrt_pos.mpr hpdet
  have hupper := (frobenius_cap C hpd htr).2
  change cornerCap κ (vertex κ A)*ENNReal.ofReal (sqrt T.det)≤ENNReal.ofReal (200000*(1+‖T-1‖)) at hupper
  have hu : cornerCap κ (vertex κ A)*ENNReal.ofReal (exp (-δ/2))≤ENNReal.ofReal (200000*κ) :=
    ((mul_le_mul_right (ENNReal.ofReal_le_ofReal hlow) _).trans hupper).trans (ENNReal.ofReal_le_ofReal (by dsimp [δ] at hF;linarith))
  have hee : exp (-δ/2)*exp (δ/2)=1 := by rw [←exp_add]; ring_nf;exact exp_zero
  have hf := mul_le_mul_left hu (ENNReal.ofReal (exp (δ/2)))
  rw [mul_assoc,←ENNReal.ofReal_mul (exp_nonneg _),hee,ENNReal.ofReal_one,mul_one,
    ←ENNReal.ofReal_mul (by positivity : 0≤200000*κ)] at hf
  exact ⟨hF,hδ,hf⟩

end
end MuonOutlier.Specht
