import MuonOutlier.BetaProposition
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! The sparse two-block example after Proposition D.1, using the actual
matrix cap, its determinant, and the top of its real spectrum. -/
namespace MuonOutlier.BetaMatrix
open MeasureTheory ProbabilityTheory Filter Set Real Matrix SphereGain SphereRotation Moments BetaTail
open scoped Topology Asymptotics
noncomputable section

/-- Determinant and largest eigenvalue of the scaled target n S/τ. -/
theorem scaled_block_geometry {n : ℕ} (A : Finset (Fin n)) (hk : 0 < A.card)
    (hl : 0 < Aᶜ.card) {s : ℝ} (hs : s∈Ioo 0 1) (hsep : (A.card:ℝ)/n < s) :
    let T := (n:ℝ) • blockTarget A s
    let θ := (A.card:ℝ)/n
    IsGreatest (spectrum ℝ T) (s/θ) ∧
      sqrt T.det = exp (-(n:ℝ)*TwoBlock.rate θ s) := by
  let N := (n:ℝ)
  let θ := (A.card:ℝ)/N
  have hsum : (A.card:ℝ)+Aᶜ.card=N := by
    dsimp only [N]
    exact_mod_cast (A.card_add_card_compl.trans (Fintype.card_fin n))
  have hK : (0:ℝ)<A.card := Nat.cast_pos.mpr hk
  have hL : (0:ℝ)<Aᶜ.card := Nat.cast_pos.mpr hl
  have hN : 0<N := by linarith
  have hθ : 0<θ := div_pos hK hN
  have hθ' : 1-θ=(Aᶜ.card:ℝ)/N := by dsimp only [θ]; field_simp; linarith
  have hθ1 : 0<1-θ := hθ'.symm ▸ div_pos hL hN
  have hs' := sub_pos.mpr hs.2
  let x := s/θ
  let y := (1-s)/(1-θ)
  have hx : 0<x := div_pos hs.1 hθ
  have hy : 0<y := div_pos hs' hθ1
  let d (j : Fin n) := if j∈A then x else y
  have he : N • blockTarget A s = Matrix.diagonal d := by
    rw [blockTarget,← Matrix.diagonal_smul]
    congr 1
    funext j
    change N*(if j∈A then s/A.card else (1-s)/Aᶜ.card) = _
    by_cases hj : j∈A
    · simp only [d,hj,ite_true,x,θ]
      field_simp
    · simp only [d,hj,ite_false,y,hθ']
      field_simp
  have hyx : y≤x := by
    change (1-s)/(1-θ)≤s/θ
    rw [div_le_div_iff₀ hθ1 hθ]
    change θ < s at hsep
    linarith
  change IsGreatest (spectrum ℝ (N • blockTarget A s)) x ∧ _
  constructor
  · rw [he,spectrum_diagonal]
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hk
    refine ⟨⟨j,by simp [d,hj]⟩,?_⟩
    rintro z ⟨i,rfl⟩
    by_cases hi : i∈A <;> simp [d,hi,hyx]
  · change sqrt (N • blockTarget A s).det = exp (-N*TwoBlock.rate θ s)
    rw [he,Matrix.det_diagonal,← A.prod_mul_prod_compl]
    have hpx : (∏ i ∈ A,d i) = x^A.card :=
      (Finset.prod_congr rfl (fun i hi => ite_eq_left hi)).trans (Finset.prod_const _)
    have hpy : (∏ i ∈ Aᶜ,d i) = y^Aᶜ.card :=
      (Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_compl.mp hi))).trans (Finset.prod_const _)
    rw [hpx,hpy,← Real.exp_log (sqrt_pos.mpr (mul_pos (pow_pos hx _) (pow_pos hy _)))]
    congr 1
    rw [Real.log_sqrt (by positivity),Real.log_mul (pow_pos hx _).ne' (pow_pos hy _).ne',
      Real.log_pow,Real.log_pow]
    dsimp only [x,y,TwoBlock.rate]
    rw [Real.log_div hs.1.ne' hθ.ne', Real.log_div hs'.ne' hθ1.ne']
    have hkt : N*θ=A.card := by dsimp [θ]; field_simp
    have hlt : N*(1-θ)=Aᶜ.card := by rw [hθ']; field_simp
    rw [← hkt,← hlt]
    ring

theorem normalized_prefactor {N θ s : ℝ} (hN : 0<N) (hθ : θ∈Ioo 0 1) (hs : 0<s) :
    prefactor N θ s * exp (-N*TwoBlock.rate θ s) / sqrt (N*(s/θ)) =
      (s-θ)*sqrt π/(exp 1*sqrt (1-θ)*sqrt s) := by
  have hr : exp (-N*TwoBlock.rate θ s)=(exp (N*TwoBlock.rate θ s))⁻¹ := by
    rw [neg_mul,exp_neg]
  rw [prefactor,hr,sqrt_mul pi_pos.le,sqrt_mul hθ.1.le,sqrt_mul hN.le,sqrt_div hs.le]
  field_simp [(sqrt_pos.mpr hN).ne',(sqrt_pos.mpr hθ.1).ne',
    (sqrt_pos.mpr (sub_pos.mpr hθ.2)).ne',(sqrt_pos.mpr hs).ne',(exp_pos _).ne']

/-- At fixed upper mass, a diverging upper rank of vanishing dimension
fraction realizes the exact constant in the square-root correction. -/
theorem sparse_block_limit {m : ℕ→ℕ} {I : (i : ℕ) → Fin 2 → Type*}
    [∀ i j,Fintype (I i j)] (e : (i:ℕ) → (Σ j,I i j) ≃ Fin (m i+1))
    {s : ℝ} (hs : s∈Ioo 0 1)
    (hk : Tendsto (fun i=>Fintype.card (I i 0)) atTop atTop)
    (hθ : Tendsto (fun i=>(Fintype.card (I i 0):ℝ)/((m i:ℝ)+1)) atTop (𝓝 0)) :
    let C := fun i => blockTarget (upperBlock (e i)) s
    let T := fun i => ((m i:ℝ)+1) • C i
    let K := fun i => cap (uniformSphere (m i+1)) (coords (m i+1)) (C i)
    (∀ᶠ i in atTop, K i ≠ ⊤) ∧
    Tendsto (fun i => (K i).toReal * sqrt (T i).det /
      sqrt (((m i:ℝ)+1) * sSup (spectrum ℝ (T i)))) atTop (𝓝 (sqrt (π*s)/exp 1)) := by
  classical
  let k (i:ℕ) := Fintype.card (I i 0)
  let l (i:ℕ) := Fintype.card (I i 1)
  let N (i:ℕ) := (m i:ℝ)+1
  let θ (i:ℕ) := (k i:ℝ)/N i
  let A (i:ℕ) := upperBlock (e i)
  let C (i:ℕ) := blockTarget (A i) s
  let T (i:ℕ) := N i • C i
  let K (i:ℕ) := cap (uniformSphere (m i+1)) (coords (m i+1)) (C i)
  have hN i : 0<N i := by dsimp [N]; positivity
  have hn (i:ℕ) : k i+l i=m i+1 := by
    simpa [k,l,Fintype.card_sigma,Fin.sum_univ_two] using Fintype.card_congr (e i)
  have hAc (i:ℕ) : (A i).card = k i := by simp [A,upperBlock,k]
  have hBc (i:ℕ) : (A i)ᶜ.card = l i := by
    rw [Finset.card_compl,Fintype.card_fin,hAc,← hn]
    omega
  change Tendsto θ atTop (𝓝 0) at hθ
  have hl : Tendsto l atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hk
    filter_upwards [hθ.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi
    have hh := (div_lt_iff₀ (hN i)).mp (show (k i:ℝ)/N i<1/2 from hi)
    have hnR : (k i:ℝ) + l i = N i := by dsimp only [N]; exact_mod_cast hn i
    exact_mod_cast (show (k i:ℝ) ≤ l i by linarith)
  let ε := min (s/2) ((1-s)/2)
  have hε : 0<ε := lt_min (half_pos hs.1) (half_pos (sub_pos.mpr hs.2))
  have hsep : ∀ᶠ i in atTop,θ i+ε≤s ∧ s≤1-ε := by
    filter_upwards [hθ.eventually_lt_const (half_pos hs.1)] with i hi
    constructor <;> linarith [min_le_left (s/2) ((1-s)/2),min_le_right (s/2) ((1-s)/2),hs.2,
      show ε=min (s/2) ((1-s)/2) from rfl]
  obtain ⟨hfinite,hequiv⟩ := critical_prefactor e (fun _=>s) hk hl hε hsep
  refine ⟨hfinite,?_⟩
  have hgeom : ∀ᶠ i in atTop, θ i∈Ioo 0 1 ∧
      sSup (spectrum ℝ (T i)) = s/θ i ∧
      sqrt (T i).det = exp (-(N i)*TwoBlock.rate (θ i) s) := by
    filter_upwards [hk.eventually_gt_atTop 0,hl.eventually_gt_atTop 0,hsep] with i hi hj hi'
    have hθi : 0<θ i := div_pos (Nat.cast_pos.mpr hi) (hN i)
    have hθs : θ i<s := by linarith [hi'.1]
    have h := scaled_block_geometry (A i) (hAc i ▸ hi) (hBc i ▸ hj) hs
      (show ((A i).card:ℝ)/((m i+1:ℕ):ℝ)<s by simpa [hAc,N,θ] using hθs)
    simp only [hAc,Nat.cast_add_one] at h
    exact ⟨⟨hθi,hθs.trans hs.2⟩,h.1.csSup_eq,h.2⟩
  have hp : ∀ᶠ i in atTop, prefactor (N i) (θ i) s≠0 := by
    filter_upwards [hgeom,hsep] with i hi hi'
    have ha := hi.1.1
    have hb := sub_pos.mpr hi.1.2
    have hc : 0<s-θ i := by linarith [hi'.1]
    unfold prefactor
    exact (mul_pos (div_pos (mul_pos hc (sqrt_pos.mpr (mul_pos pi_pos (hN i))))
      (mul_pos (exp_pos _) (sqrt_pos.mpr (mul_pos ha hb)))) (exp_pos _)).ne'
  have hratio : Tendsto (fun i=>(K i).toReal / prefactor (N i) (θ i) s) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hp).mp hequiv
  let f (u:ℝ) := (s-u)*sqrt π/(exp 1*sqrt (1-u)*sqrt s)
  have hf : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num [hs.1.ne',(sqrt_pos.mpr hs.1).ne',(exp_pos _).ne'])
  have h0 : f 0=sqrt (π*s)/exp 1 := by
    simp only [f,sub_zero,sqrt_one,mul_one,sqrt_mul pi_pos.le]
    field_simp [(sqrt_pos.mpr hs.1).ne',(exp_pos _).ne']
    nlinarith [sq_sqrt hs.1.le]
  have hlim := hratio.mul (hf.tendsto.comp hθ)
  rw [one_mul,h0] at hlim
  apply hlim.congr'
  filter_upwards [hgeom,hp] with i hi hp'
  change ((K i).toReal / prefactor (N i) (θ i) s)*f (θ i) =
    (K i).toReal * sqrt (T i).det / sqrt (N i * sSup (spectrum ℝ (T i)))
  rw [hi.2.1,hi.2.2,show f (θ i) = _ from (normalized_prefactor (hN i) hi.1 hs.1).symm]
  field_simp

end
end MuonOutlier.BetaMatrix
