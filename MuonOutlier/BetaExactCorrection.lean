import MuonOutlier.BetaExactTwo
import MuonOutlier.SpechtTail

/-! Exact determinant correction for the two high coordinates in Appendix B. -/
namespace MuonOutlier.BetaExactTwo
open Real ProbabilityTheory MeasureTheory Filter Set BetaMatrix BetaCutoff Moments Matrix SphereGain SphereRotation
open scoped ENNReal BigOperators
noncomputable section

theorem pair_correction {m : ℕ} (hm : 2<m+1) (A : Finset (Fin (m+1))) (hk : A.card=2)
    (s : ℝ) (hs : 2/((m+1:ℕ):ℝ)<s) (hs' : s<1) :
    let N:=((m+1:ℕ):ℝ)
    let C:=blockTarget A s
    cap (uniformSphere (m+1)) (coords (m+1)) C*ENNReal.ofReal (sqrt ((N • C).det))=
      ENNReal.ofReal (N*s/2) := by
  classical
  let N:=((m+1:ℕ):ℝ)
  let k:=Aᶜ.card
  let b:=(k:ℝ)/2
  have hn : 0<N := by unfold N; positivity
  have hn' : (A.card:ℝ)+(k:ℝ)=N := by
    dsimp only [N]
    exact_mod_cast (by simp [k,Finset.card_compl,hk]; omega : A.card+k=m+1)
  have hk0 : 0<k := by simp [k,Finset.card_compl,hk]; omega
  have hb : 0<b := half_pos (Nat.cast_pos.mpr hk0)
  have hN : 2*(1+b)=N := by dsimp only [b]; rw [hk,Nat.cast_ofNat] at hn'; linarith
  have hsp : 0<s := (div_pos (by norm_num) hn).trans hs
  have hI (j:Fin 2) : Nonempty (Specht.Fiber A j) := by
    fin_cases j <;> apply Fintype.card_pos_iff.mp
    · change 0<Fintype.card (Specht.Fiber A 0)
      rw [Specht.upper_fiber,hk]; norm_num
    · change 0<Fintype.card (Specht.Fiber A 1)
      rw [Specht.lower_fiber]; exact hk0
  have hmean : (Fintype.card (Specht.Fiber A 0):ℝ)/((m:ℝ)+1)<s := by simpa [Specht.upper_fiber,hk] using hs
  obtain ⟨q,hq,_⟩ := exact_threshold (Equiv.sigmaFiberEquiv (Specht.label A)) hmean hs'
  simp only [Specht.upper_fiber,Specht.lower_fiber,hk,Nat.cast_ofNat,div_self (by norm_num : (2:ℝ)≠0),Specht.fiber_block] at hq
  have hq1 : q∈Ico 0 1 := ⟨hq.1.1.le,hq.1.2.trans hs'⟩
  have hcond := tail_mean hb hq1
  have hprob := tail_prob hb hq1
  have hroot : tailMean (betaMeasure 1 b) q=s := hq.2.1
  have he : N*(1-s)/(k:ℝ) = 1-q := by
    rw [hroot] at hcond
    apply (div_eq_iff (Nat.cast_pos.mpr hk0).ne').mpr
    have hbb : b+1≠0 := by linarith
    field_simp [hbb] at hcond
    have hNk : N=2+(k:ℝ) := by simpa [hk] using hn'.symm
    rw [hNk]
    dsimp only [b] at hcond
    nlinarith
  let u:=N*s/2
  have hu : 0<u := div_pos (mul_pos hn hsp) (by norm_num)
  have hd : N • blockTarget A s=diagonal (fun i=>if i∈A then u else 1-q) := by
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases hi : i∈A
      · simp [blockTarget,hi,hk,u,mul_div_assoc]
      · simpa [blockTarget,hi,k,mul_div_assoc] using he
    · simp [blockTarget,hij]
  have hprod : (∏ i:Fin (m+1),if i∈A then u else 1-q)=u^2*(1-q)^k := by
    rw [←Finset.prod_mul_prod_compl A]
    have h₁ : (∏ i∈A,if i∈A then u else 1-q)=∏ _i∈A,u := Finset.prod_congr rfl fun i hi=>ite_eq_left hi
    have h₂ : (∏ i∈Aᶜ,if i∈A then u else 1-q)=∏ _i∈Aᶜ,(1-q) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.mem_compl.mp hi)]
    simp [h₁,h₂,hk,k]
  have ht : 0<1-q := sub_pos.mpr hq1.2
  have hp : (1-q)^k=((1-q)^b)^2 := by
    rw [←Real.rpow_natCast (1-q) k,←Real.rpow_mul_natCast ht.le]
    congr 1
    dsimp only [b]; push_cast; ring
  change cap _ _ _*ENNReal.ofReal (sqrt ((N • blockTarget A s).det))=ENNReal.ofReal u
  rw [hd,det_diagonal,hprod,hp,←mul_pow,sqrt_sq (mul_nonneg hu.le (rpow_pos_of_pos ht b).le),hq.2.2]
  have hm' : betaMeasure 1 b (Ici q)=ENNReal.ofReal ((1-q)^b) := by
    have := isProbabilityMeasureBeta zero_lt_one hb
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal hprob)
  rw [hm',ENNReal.ofReal_mul hu.le,mul_left_comm,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos ht b)).ne' ENNReal.ofReal_ne_top,mul_one]

end
end MuonOutlier.BetaExactTwo
