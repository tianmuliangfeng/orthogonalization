import MuonOutlier.SparseBlockThreshold
import MuonOutlier.UniformSharpExamples
import MuonOutlier.SpechtTail

/-! The exact Frobenius correction for a two-level spectrum (Appendix C). -/
namespace MuonOutlier.BetaMatrix
open Set Real Filter Matrix Moments SphereGain SphereRotation BetaTail Asymptotics
open scoped Matrix.Norms.Frobenius Topology
noncomputable section

def deviationScale (N θ s : ℝ) := sqrt N*(s-θ)/sqrt (θ*(1-θ))

theorem two_level_frobenius {m : ℕ} (A : Finset (Fin (m+1)))
    (hk : 0<A.card) (hl : 0<Aᶜ.card) {s : ℝ} (hs : s∈Ioo 0 1)
    (hsep : (A.card:ℝ)/((m+1:ℕ):ℝ)<s) :
    let N := ((m+1:ℕ):ℝ)
    ‖N • blockTarget A s-1‖ = deviationScale N ((A.card:ℝ)/N) s := by
  let N := ((m+1:ℕ):ℝ)
  let θ := (A.card:ℝ)/N
  let p := (s-θ)/(1-θ)
  have hK : (0:ℝ)<A.card := Nat.cast_pos.mpr hk
  have hL : (0:ℝ)<Aᶜ.card := Nat.cast_pos.mpr hl
  have hn : 0<N := by dsimp [N]; positivity
  have hsum : (A.card:ℝ)+Aᶜ.card=N := by
    dsimp only [N]; exact_mod_cast (A.card_add_card_compl.trans (Fintype.card_fin _))
  have hid : 1-θ=(Aᶜ.card:ℝ)/N := by dsimp [θ];field_simp;linarith
  have hθ := div_pos hK hn
  have hθ1 : 0<1-θ := hid.symm ▸ div_pos hL hn
  have hsp : 0<s-θ := sub_pos.mpr hsep
  have hp : p∈Ioo 0 1 := ⟨div_pos hsp hθ1,(div_lt_one hθ1).mpr (by linarith [hs.2])⟩
  have hp' : p = (s*N-A.card)/Aᶜ.card := by
    dsimp only [p]
    rw [hid]
    dsimp only [θ]
    field_simp
  have hC : blockTarget A s = UniformSlab.profile A p := by
    unfold blockTarget UniformSlab.profile
    congr 1
    funext i
    by_cases hi : i∈A
    · simp only [hi,ite_true,UniformSlab.levels,hp']
      change s / A.card = (1 - (s*N-A.card)/Aᶜ.card + (s*N-A.card)/Aᶜ.card*N/A.card)/N
      field_simp [hK.ne',hL.ne',hn.ne']
      linear_combination (s*N-A.card) * hsum
    · simp only [hi,ite_false,UniformSlab.levels,hp',add_zero]
      change (1-s)/Aᶜ.card = (1-(s*N-A.card)/Aᶜ.card)/N
      field_simp [hL.ne',hn.ne']
      linarith
  have hnorm := UniformSlab.profile_deviation A hk p hp
  change ‖N • blockTarget A s-1‖ = deviationScale N θ s
  rw [hC]
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg (sqrt_nonneg _) hsp.le) (sqrt_nonneg _))).mp
  rw [hnorm,div_pow (sqrt N*(s-θ)) (sqrt (θ*(1-θ))) 2,
    mul_pow (sqrt N) (s-θ) 2,sq_sqrt hn.le,sq_sqrt (mul_nonneg hθ.le hθ1.le)]
  change p^2*N*(N-A.card)/A.card = N*(s-θ)^2/(θ*(1-θ))
  rw [hp',hid]
  dsimp only [θ]
  have hdiff : N-A.card = Aᶜ.card := by linarith
  rw [hdiff]
  field_simp [hn.ne',hK.ne',hL.ne']

/-- D.1 expressed using the actual upper coordinate set, including moving
sets without an a priori positivity condition on their first few widths. -/
theorem set_prefactor {m : ℕ→ℕ} (A : (i:ℕ)→Finset (Fin (m i+1))) (s : ℕ→ℝ)
    (hk : Tendsto (fun i=>(A i).card) atTop atTop)
    (hl : Tendsto (fun i=>(A i)ᶜ.card) atTop atTop)
    {ε:ℝ} (hε : 0<ε) (hsep : ∀ᶠ i in atTop,( (A i).card:ℝ)/((m i:ℝ)+1)+ε≤s i ∧ s i≤1-ε) :
    let K := fun i=>cap (uniformSphere (m i+1)) (coords (m i+1)) (blockTarget (A i) (s i))
    (∀ᶠ i in atTop,K i≠⊤) ∧ ((fun i=>(K i).toReal) ~[atTop]
      fun i=>prefactor ((m i:ℝ)+1) (((A i).card:ℝ)/((m i:ℝ)+1)) (s i)) := by
  have h := @critical_prefactor m (fun i j=>Specht.Fiber (A i) j) _
    (fun i=>Equiv.sigmaFiberEquiv (Specht.label (A i))) s
  simpa only [Specht.upper_fiber,Specht.lower_fiber,Specht.fiber_block] using
    h (by simpa only [Specht.upper_fiber] using hk) (by simpa only [Specht.lower_fiber] using hl)
      hε (by simpa only [Specht.upper_fiber] using hsep)

/-- The ratio K(C)√det(nC)/‖nC−I‖ tends to √π/e.  The proof also permits
moving masses and dimension fractions satisfying the separation of D.1. -/
theorem frobenius_prefactor {m : ℕ→ℕ} (A : (i:ℕ)→Finset (Fin (m i+1))) (s : ℕ→ℝ)
    (hk : Tendsto (fun i=>(A i).card) atTop atTop)
    (hl : Tendsto (fun i=>(A i)ᶜ.card) atTop atTop)
    {ε:ℝ} (hε : 0<ε) (hsep : ∀ᶠ i in atTop,((A i).card:ℝ)/((m i:ℝ)+1)+ε≤s i ∧ s i≤1-ε) :
    let C := fun i=>blockTarget (A i) (s i)
    let T := fun i=>((m i:ℝ)+1) • C i
    let K := fun i=>cap (uniformSphere (m i+1)) (coords (m i+1)) (C i)
    Tendsto (fun i=>(K i).toReal*sqrt (T i).det / ‖T i-1‖) atTop (𝓝 (sqrt π/exp 1)) := by
  let N (i:ℕ) := (m i:ℝ)+1
  let θ (i:ℕ) := ((A i).card:ℝ)/N i
  have hP := (set_prefactor A s hk hl hε hsep).2
  obtain ⟨φ,hφ,hEq⟩ := hP.exists_eq_mul
  have hh := hφ.mul_const (sqrt π/exp 1)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [hEq,hk.eventually_gt_atTop 0,hl.eventually_gt_atTop 0,hsep] with i hi hik hil hs
  have hN : 0<N i := by dsimp [N]; positivity
  have ht : 0<θ i := div_pos (Nat.cast_pos.mpr hik) hN
  have ht' : θ i<s i := by change θ i+ε≤s i ∧ _ at hs;linarith [hs.1]
  have hs1 : s i<1 := by linarith [hs.2]
  have hx := scaled_block_geometry (A i) hik hil (show s i∈Ioo 0 1 from ⟨ht.trans ht',hs1⟩) (by simpa [θ,N] using ht')
  have hy := two_level_frobenius (A i) hik hil (show s i∈Ioo 0 1 from ⟨ht.trans ht',hs1⟩) (by simpa [θ,N] using ht')
  dsimp only at hx hy hi ⊢
  simp only [Nat.cast_add_one] at hx hy
  rw [hx.2,hy,hi]
  change _ = φ i * prefactor (N i) (θ i) (s i) * exp (-(N i)*TwoBlock.rate (θ i) (s i)) /
    deviationScale (N i) (θ i) (s i)
  rw [neg_mul,exp_neg,prefactor,deviationScale,sqrt_mul pi_pos.le]
  field_simp [(exp_pos _).ne',(sqrt_pos.mpr hN).ne',(sub_pos.mpr ht').ne',
    (sqrt_pos.mpr (mul_pos ht (sub_pos.mpr (ht'.trans hs1)))).ne']
  ring_nf
  rw [mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr (show 0<θ i-(θ i)^2 by
    nlinarith [mul_pos ht (sub_pos.mpr (ht'.trans hs1))])).ne',mul_one]

end
end MuonOutlier.BetaMatrix
