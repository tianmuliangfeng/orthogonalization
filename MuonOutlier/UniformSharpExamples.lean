import MuonOutlier.UniformMatrixCap
import Mathlib.Analysis.Matrix.Normed

/-! Sharpness in B.3: an arbitrary two-level trace-one spectrum, with its
exact Frobenius deviation and explicit finite-width correction bounds. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory Real Matrix QuadraticSmallBall Moments SphereGain
open scoped Matrix.Norms.Frobenius ENNReal
noncomputable section

def levels {n : ℕ} (A : Finset (Fin n)) (p : ℝ) (i : Fin n) :=
  1-p + (if i ∈ A then p*n/A.card else 0)

def profile {n : ℕ} (A : Finset (Fin n)) (p : ℝ) : Mat n :=
  diagonal (fun i => levels A p i / n)

theorem split_sum {n : ℕ} (A : Finset (Fin n)) (x y : ℝ) :
    (∑ i : Fin n, if i ∈ A then x else y) = A.card*x+((n:ℝ)-A.card)*y := by
  classical
  rw [← Finset.sum_add_sum_compl A]
  have h₁ : (∑ i ∈ A, if i ∈ A then x else y) = ∑ _i ∈ A, x :=
    Finset.sum_congr rfl fun i hi => ite_eq_left hi
  have h₂ : (∑ i ∈ Aᶜ, if i ∈ A then x else y) = ∑ _i ∈ Aᶜ, y :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi)
  rw [h₁,h₂]
  have hk : A.card ≤ n := by simpa using Finset.card_le_univ A
  simp [Finset.card_compl,Nat.cast_sub hk,nsmul_eq_mul]

theorem actual_profile {m : ℕ} (A : Finset (Fin (m+1))) (hA : 0 < A.card)
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    (profile A p).PosDef ∧ (profile A p).trace=1 ∧
    ((m+1:ℕ):ℝ) • profile A p = diagonal (levels A p) := by
  let N := ((m+1:ℕ):ℝ)
  have hn : 0 < N := by dsimp [N]; positivity
  have hk : 0 < (A.card:ℝ) := Nat.cast_pos.mpr hA
  have he i : 0 < levels A p i := by
    unfold levels
    split_ifs <;> linarith [hp.2, div_nonneg (mul_nonneg hp.1.le hn.le) hk.le]
  refine ⟨Matrix.PosDef.diagonal fun i => div_pos (he i) hn,?_,?_⟩
  · rw [profile, trace_diagonal, ← Finset.sum_div]
    have h : ∑ i, levels A p i = N := by
      simp only [levels,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,split_sum,mul_zero,add_zero]
      change N*(1-p) + A.card*(p*N/A.card) = N
      field_simp [hk.ne']
      ring
    rw [h,div_self hn.ne']
  · ext i j
    by_cases h : i=j
    · subst j
      simp only [profile,Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul]
      change N*(levels A p i/N)=_
      field_simp [hn.ne']
    · simp [profile,Matrix.diagonal_apply_ne _ h]

theorem profile_deviation {m : ℕ} (A : Finset (Fin (m+1))) (hA : 0 < A.card)
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    ‖((m+1:ℕ):ℝ) • profile A p - 1‖^2 =
      p^2 * (m+1:ℕ) * (((m+1:ℕ):ℝ)-A.card) / A.card := by
  let N := ((m+1:ℕ):ℝ)
  have he : ((m+1:ℕ):ℝ) • profile A p - 1 = diagonal (fun i => levels A p i-1) := by
    rw [(actual_profile A hA p hp).2.2]
    ext i j
    by_cases hh : i=j <;> simp [hh]
  rw [he,Matrix.frobenius_norm_diagonal,EuclideanSpace.real_norm_sq_eq]
  have hs (i) : (WithLp.toLp 2 (fun i => levels A p i-1) i)^2 =
      if i ∈ A then (p*N/A.card-p)^2 else p^2 := by
    change (levels A p i-1)^2 = _
    by_cases hi : i ∈ A
    · simp [levels,hi,N]
      ring
    · simp [levels,hi]
  simp_rw [hs]
  rw [split_sum]
  have hk : 0 < (A.card:ℝ) := Nat.cast_pos.mpr hA
  dsimp [N]
  field_simp [hk.ne']
  ring

def factor {m : ℕ} (C : Mat (m+1)) :=
  (cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C *
    ENNReal.ofReal (sqrt ((((m+1:ℕ):ℝ) • C).det))).toReal

theorem factor_bounds {m : ℕ} (hm : 1 ≤ m) (C : Mat (m+1)) (hC : C.PosDef) (hc : C.trace=1) :
    matchingConstant*(1+‖((m+1:ℕ):ℝ) • C - 1‖) ≤ factor C ∧
      factor C ≤ min (500*((m+1:ℕ):ℝ)) (800*sqrt ((m+1:ℕ)*operatorNorm (((m+1:ℕ):ℝ) • C))) := by
  have h := (uniform_cap hm C hC hc).2
  have hl := matching_lower C hC hc
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have h₁ := ENNReal.toReal_mono hf hl
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hx : 0 ≤ matchingConstant*(1+‖((m+1:ℕ):ℝ) • C - 1‖) :=
    mul_nonneg matchingConstant_pos.le (by positivity)
  have hu : 0 ≤ min (500*((m+1:ℕ):ℝ)) (800*sqrt ((m+1:ℕ)*operatorNorm (((m+1:ℕ):ℝ) • C))) :=
    le_min (by positivity) (by positivity)
  rw [ENNReal.toReal_ofReal hx] at h₁
  rw [ENNReal.toReal_ofReal hu] at h₂
  exact ⟨h₁,h₂⟩

/-- At every width n≥2 there exists a positive definite trace-one profile
whose correction is at least c n. Every such target satisfies the 500 n upper bound. -/
theorem worst_order {m : ℕ} (hm : 1 ≤ m) :
    (∀ C : Mat (m+1), C.PosDef → C.trace=1 → factor C ≤ 500*((m+1:ℕ):ℝ)) ∧
    ∃ C : Mat (m+1), C.PosDef ∧ C.trace=1 ∧ matchingConstant/4*(m+1:ℕ) ≤ factor C := by
  refine ⟨fun C hC hc => (factor_bounds hm C hC hc).2.trans (min_le_left _ _),?_⟩
  let A : Finset (Fin (m+1)) := {0}
  have ha : A.card=1 := Finset.card_singleton _
  have hk : 0 < A.card := by rw [ha]; decide
  obtain ⟨hC,htr,_⟩ := actual_profile A hk (1/2) (by constructor <;> norm_num)
  refine ⟨profile A (1/2),hC,htr,?_⟩
  have hsq := profile_deviation A hk (1/2) (by constructor <;> norm_num)
  rw [ha] at hsq
  let F := ‖((m+1:ℕ):ℝ) • profile A (1/2)-1‖
  let N := ((m+1:ℕ):ℝ)
  have hn : 2 ≤ N := by dsimp only [N]; exact_mod_cast (show 2 ≤ m+1 by omega)
  have hf : 0 ≤ F := norm_nonneg _
  have he : F^2 = 1/4*N*(N-1) := by dsimp only [F,N]; norm_num at hsq ⊢; exact hsq
  have hlow : N/4 ≤ F := by
    apply (sq_le_sq₀ (by linarith) hf).mp
    nlinarith [mul_nonneg (by linarith : 0 ≤ N) (by linarith : 0 ≤ N-2)]
  apply le_trans _ (factor_bounds hm _ hC htr).1
  change matchingConstant / 4 * N ≤ matchingConstant*(1+F)
  nlinarith [mul_le_mul_of_nonneg_left hlow matchingConstant_pos.le,matchingConstant_pos]

theorem block_order {m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin (m+1))) {p a b : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (ha : 0<a) (hb : b<1)
    (hlo : a*((m+1:ℕ):ℝ) ≤ A.card) (hhi : (A.card:ℝ) ≤ b*(m+1:ℕ)) :
    let C := profile A p
    C.PosDef ∧ C.trace=1 ∧ operatorNorm (((m+1:ℕ):ℝ) • C) ≤ 1+p/a ∧
      matchingConstant*p*sqrt (1-b)*sqrt (m+1:ℕ) ≤ factor C ∧
      factor C ≤ 800*sqrt (1+p/a)*sqrt (m+1:ℕ) := by
  let N := ((m+1:ℕ):ℝ)
  let k := (A.card:ℝ)
  have hn : 0 < N := by dsimp [N]; positivity
  have hk : 0 < k := (mul_pos ha hn).trans_le hlo
  have hA : 0 < A.card := Nat.cast_pos.mp hk
  have hkN : k ≤ N := by dsimp only [k,N]; exact_mod_cast (show A.card ≤ m+1 by simpa using Finset.card_le_univ A)
  have hp0 := hp.1
  obtain ⟨hC,ht,he⟩ := actual_profile A hA p hp
  let C := profile A p
  let F := ‖N • C-1‖
  have hop : operatorNorm (N • C) ≤ 1+p/a := by
    rw [show N • C = diagonal (levels A p) from he]
    rw [show operatorNorm (diagonal (levels A p)) = ‖levels A p‖ from Matrix.l2_opNorm_diagonal _]
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 1+p/a by linarith [div_nonneg hp.1.le ha.le])).mpr
    intro i
    have hx : p*N/k ≤ p/a := by
      rw [div_le_div_iff₀ hk ha]
      nlinarith [mul_le_mul_of_nonneg_left hlo hp.1.le]
    change |levels A p i| ≤ _
    unfold levels
    split_ifs <;> dsimp only [N,k] at * <;> rw [abs_of_nonneg (by
      linarith [hp.2,div_nonneg (mul_nonneg hp.1.le hn.le) hk.le])] <;>
      linarith [hp.1,div_nonneg hp.1.le ha.le]
  have hnorm : F^2 = p^2*N*(N-k)/k := profile_deviation A hA p hp
  have hFk : (p*sqrt (1-b)*sqrt N)^2 ≤ F^2 := by
    rw [hnorm,mul_pow,mul_pow, Real.sq_sqrt hn.le,Real.sq_sqrt (sub_nonneg.mpr hb.le),le_div_iff₀ hk]
    have h1 : (1-b)*k ≤ N-k := by
      have h2 := mul_le_mul_of_nonneg_left hkN (sub_nonneg.mpr hb.le)
      change k ≤ b*N at hhi
      linarith
    calc
      _ = (p^2*N)*((1-b)*k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) hn.le)
  have hF := (sq_le_sq₀ (mul_nonneg (mul_nonneg hp.1.le (sqrt_nonneg _)) (sqrt_nonneg _)) (norm_nonneg _)).mp hFk
  have hK := factor_bounds hm C hC ht
  refine ⟨hC,ht,hop,?_,?_⟩
  · change matchingConstant*p*sqrt (1-b)*sqrt N ≤ _
    apply le_trans _ hK.1
    change _ ≤ matchingConstant*(1+F)
    nlinarith [mul_le_mul_of_nonneg_left hF matchingConstant_pos.le,matchingConstant_pos]
  · apply (hK.2.trans (min_le_right _ _)).trans
    change 800*sqrt (N*operatorNorm (N • C)) ≤ 800*sqrt (1+p/a)*sqrt N
    calc
      _ ≤ 800*sqrt (N*(1+p/a)) := by gcongr
      _ = _ := by rw [Real.sqrt_mul hn.le]; ring

/-- Balanced blocks give a fixed nonflat profile at every even width:
the upper mass is 3/4, the lower mass 1/4. -/
theorem balanced_example (j : ℕ) :
    ∃ C : Mat ((2*j+1)+1), C.PosDef ∧ C.trace=1 ∧
      operatorNorm (((2*j+1+1:ℕ):ℝ) • C) ≤ 2 ∧
      (matchingConstant/2*sqrt (1/2))*sqrt (2*j+1+1:ℕ) ≤ factor C ∧
      factor C ≤ (800*sqrt 2)*sqrt (2*j+1+1:ℕ) := by
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq (s:=Finset.univ (α:=Fin ((2*j+1)+1)))
    (n:=j+1) (by simp; omega)
  have he : (1/2:ℝ)*(2*j+1+1:ℕ) = A.card := by rw [hA]; push_cast; ring
  have h := block_order (m:=2*j+1) (by omega) A (p:=1/2) (a:=1/2) (b:=1/2)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) he.le he.ge
  refine ⟨profile A (1/2), h.1,h.2.1,?_,?_,?_⟩
  · norm_num at h ⊢; exact h.2.2.1
  · have hx := h.2.2.2.1
    rw [show 1-(1:ℝ)/2=1/2 by norm_num] at hx
    simpa only [div_eq_mul_inv,one_mul] using hx
  · simpa only [show (1:ℝ)+(1/2)/(1/2)=2 by norm_num] using h.2.2.2.2

end
end MuonOutlier.UniformSlab
