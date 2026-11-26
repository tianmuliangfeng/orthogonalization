import MuonOutlier.SignProbability
import MuonOutlier.RadialMoments
import MuonOutlier.SphereRotation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Independence.Integration

/-! Sign estimates for centered quadratic polynomials of independent real standard Gaussians. -/
namespace MuonOutlier.QuadraticSign
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Matrix
noncomputable section

/-- Differentiating the identity M'(t)=t M(t) for the standard normal MGF
gives its even-moment recurrence at the origin. -/
theorem normal_moment_step (k : ℕ) :
    (∫ x : ℝ, x^(k+2) ∂gaussianReal 0 1) =
      (k+1:ℕ) * ∫ x : ℝ, x^k ∂gaussianReal 0 1 := by
  let e : ℝ → ℝ := fun t => exp (t^2/2)
  have he : deriv e = id * e := by
    funext t
    have H := (((hasDerivAt_id t).pow 2).div_const 2).exp
    convert! H.deriv using 1
    dsimp [e]
    ring
  have H (j : ℕ) : iteratedDeriv j e 0 = ∫ x : ℝ, x^j ∂gaussianReal 0 1 := by
    have hh := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) j
    rw [mgf_fun_id_gaussianReal] at hh
    simpa [e] using hh
  rw [← H, ← H, iteratedDeriv_succ', he, iteratedDeriv_mul (by fun_prop) (by unfold e; fun_prop)]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_id]
  · intro j hj hj1
    by_cases hj0 : j = 0 <;> simp [iteratedDeriv_id,hj0,hj1]
  · simp

private theorem normal_pow_int (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) := by
  have H := (memLp_id_gaussianReal' (μ := 0) (v := 1) k (by simp)).integrable_norm_pow'
  exact H.mono' (by fun_prop) (ae_of_all _ fun x => by simp [norm_pow])

/-- The first, second and fourth moments of the centered Gaussian square. -/
theorem centered_square_moments :
    (∫ x : ℝ, x^2-1 ∂gaussianReal 0 1) = 0 ∧
    (∫ x : ℝ, (x^2-1)^2 ∂gaussianReal 0 1) = 2 ∧
    (∫ x : ℝ, (x^2-1)^4 ∂gaussianReal 0 1) = 60 := by
  have h2 := normal_moment_step 0
  have h4 := normal_moment_step 2
  have h6 := normal_moment_step 4
  have h8 := normal_moment_step 6
  norm_num at h2 h4 h6 h8
  let μ := gaussianReal 0 1
  have i2 := normal_pow_int 2
  have i4 := normal_pow_int 4
  have i6 := normal_pow_int 6
  have i8 := normal_pow_int 8
  have i0 := integrable_const (μ := μ) (1:ℝ)
  constructor
  · rw [integral_sub i2 i0, h2]
    simp
  constructor
  · simp_rw [show ∀ x : ℝ, (x^2-1)^2=x^4 - 2*x^2 + 1 by intro x; ring]
    rw [integral_add (f := fun x : ℝ => x^4 - 2*x^2) (i4.sub (i2.const_mul 2)) i0, integral_sub i4 (i2.const_mul 2), integral_const_mul]
    norm_num [h2, h4]
  · simp_rw [show ∀ x : ℝ, (x^2-1)^4=x^8-4*x^6+6*x^4-4*x^2+1 by intro x; ring]
    rw [integral_add (f := fun x : ℝ => x^8-4*x^6+6*x^4-4*x^2) ((((i8.sub (i6.const_mul 4)).add (i4.const_mul 6)).sub (i2.const_mul 4))) i0,
      integral_sub (f := fun x : ℝ => x^8-4*x^6+6*x^4) ((i8.sub (i6.const_mul 4)).add (i4.const_mul 6)) (i2.const_mul 4),
      integral_add (f := fun x : ℝ => x^8-4*x^6) (i8.sub (i6.const_mul 4)) (i4.const_mul 6), integral_sub i8 (i6.const_mul 4)]
    norm_num [integral_const_mul, h2, h4, h6, h8]

private theorem normal_centered_pow_int (a : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ => (a*(x^2-1))^p) (gaussianReal 0 1) := by
  have hi (j : ℕ) : Integrable (fun x : ℝ =>
      (x^2)^j * (-1:ℝ)^(p-j) * (p.choose j:ℝ)) (gaussianReal 0 1) := by
    simpa only [← pow_mul] using (((normal_pow_int (2*j)).mul_const ((-1:ℝ)^(p-j))).mul_const (p.choose j:ℝ))
  simpa only [mul_pow, sub_eq_add_neg, add_pow] using
    (integrable_finsetSum (Finset.range (p+1)) (fun j _ => hi j)).const_mul (a^p)

private theorem binomial_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} (hab : IndepFun A B μ)
    (ha : ∀ p : ℕ, Integrable (fun w => A w^p) μ)
    (hb : ∀ p : ℕ, Integrable (fun w => B w^p) μ) (k : ℕ) :
    Integrable (fun w => (A w + B w)^k) μ ∧
    (∫ w, (A w+B w)^k ∂μ) = ∑ j ∈ Finset.range (k+1),
      (∫ w, A w^j ∂μ) * (∫ w, B w^(k-j) ∂μ) * (k.choose j : ℝ) := by
  have hp (i j : ℕ) : IndepFun (fun w => A w ^ i) (fun w => B w ^ j) μ :=
    hab.comp (φ := fun z : ℝ => z^i) (ψ := fun z : ℝ => z^j) (by fun_prop) (by fun_prop)
  have hi (j : ℕ) : Integrable (fun w => A w^j * B w^(k-j) * (k.choose j:ℝ)) μ :=
    ((hp j (k-j)).integrable_mul (ha j) (hb (k-j))).mul_const _
  simp_rw [add_pow]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const, (hp j (k-j)).integral_fun_mul_eq_mul_integral
    (ha _).aestronglyMeasurable (hb _).aestronglyMeasurable]

/-- Independence propagates the fourth-moment bound across a finite sum of
centered variables. The mixed second moments in the expansion have coefficient six. -/
theorem sum_centered_moments {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (v : ι → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hint : ∀ i (p : ℕ), Integrable (fun w => X i w^p) μ)
    (hc : ∀ i, (∫ w, X i w ∂μ) = 0)
    (hv : ∀ i, (∫ w, X i w^2 ∂μ) = v i)
    (h4 : ∀ i, (∫ w, X i w^4 ∂μ) ≤ 15*(v i)^2) (s : Finset ι) :
    let S := fun w => ∑ i ∈ s, X i w
    (∀ p : ℕ, Integrable (fun w => S w^p) μ) ∧ (∫ w, S w ∂μ) = 0 ∧
    (∫ w, S w^2 ∂μ) = ∑ i ∈ s, v i ∧
    (∫ w, S w^4 ∂μ) ≤ 15*(∑ i ∈ s, v i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    let S := fun w => ∑ j ∈ s, X j w
    change (∀ p : ℕ, Integrable (fun w => S w^p) μ) ∧ _ at ih
    obtain ⟨hi, h1s, h2s, h4s⟩ := ih
    change (∫ w, S w ∂μ) = 0 at h1s
    change (∫ w, S w^2 ∂μ) = _ at h2s
    change (∫ w, S w^4 ∂μ) ≤ _ at h4s
    have hd : IndepFun (X i) S μ := by
      convert! (hind.indepFun_finsetSum_of_notMem hX his).symm using 1
      ext w
      simp [S]
    have hbin := binomial_moment hd (hint i) hi
    dsimp only
    simp only [Finset.sum_insert his]
    change (∀ p : ℕ, Integrable (fun w => (X i w+S w)^p) μ) ∧ _
    refine ⟨fun p => (hbin p).1, ?_, ?_, ?_⟩
    · change (∫ w, X i w + S w ∂μ) = 0
      rw [integral_add (by simpa only [pow_one] using hint i 1) (by simpa only [pow_one] using hi 1), hc, h1s, zero_add]
    · change (∫ w, (X i w+S w)^2 ∂μ) = _
      rw [(hbin 2).2]
      norm_num [Finset.sum_range_succ, hc, h1s, hv, h2s, Nat.choose]
      ring
    · change (∫ w, (X i w+S w)^4 ∂μ) ≤ _
      rw [(hbin 4).2]
      norm_num [Finset.sum_range_succ, hc, h1s, hv, h2s, Nat.choose]
      have hvi : 0 ≤ v i := by rw [← hv]; positivity
      have hvs : 0 ≤ ∑ j ∈ s, v j := by rw [← h2s]; positivity
      nlinarith [h4 i, mul_nonneg hvi hvs]

/-- A diagonal centered real quadratic form of product standard Gaussian
coordinates has both signs with probability at least 1/60 when nonconstant. -/
theorem diagonal_positive {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) :
    1/60 ≤ (Measure.pi (fun _ : ι => gaussianReal 0 1)).real
      {g | 0 < ∑ i, a i*((g i)^2-1)} := by
  classical
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let X := fun (i : ι) (g : ι → ℝ) => a i*((g i)^2-1)
  let v := fun i => 2*(a i)^2
  have hm (i : ι) : Measurable (X i) := by dsimp [X]; fun_prop
  have hd : iIndepFun X μ := iIndepFun_pi (X := fun i (z : ℝ) => a i * (z^2-1))
    (fun i => by fun_prop)
  have hi (i : ι) (p : ℕ) : Integrable (fun w => (X i w)^p) μ :=
    integrable_comp_eval (X := fun _ : ι => ℝ) (μ := fun _ => gaussianReal 0 1) (normal_centered_pow_int (a i) p)
  have heval (i : ι) (p : ℕ) : (∫ g, (X i g)^p ∂μ) =
      (a i)^p * ∫ z : ℝ, (z^2-1)^p ∂gaussianReal 0 1 := by
    rw [show (∫ g, (X i g)^p ∂μ) = ∫ z : ℝ, (a i*(z^2-1))^p ∂gaussianReal 0 1 from
      integral_comp_eval (X := fun _ : ι => ℝ) (μ := fun _ => gaussianReal 0 1)
        (f := fun z : ℝ => (a i*(z^2-1))^p) (by fun_prop)]
    simp only [mul_pow, integral_const_mul]
  have hc (i : ι) : (∫ w, X i w ∂μ) = 0 := by
    simpa only [pow_one, centered_square_moments.1, mul_zero] using heval i 1
  have hv (i : ι) : (∫ w, (X i w)^2 ∂μ) = v i := by
    rw [heval, centered_square_moments.2.1]
    ring
  have h4 (i : ι) : (∫ w, (X i w)^4 ∂μ) ≤ 15*(v i)^2 := by
    rw [heval, centered_square_moments.2.2]
    dsimp [v]
    apply le_of_eq
    ring
  obtain ⟨hiS, h1S, h2S, h4S⟩ := sum_centered_moments X v hm hd hi hc hv h4 Finset.univ
  have hp : 0 < ∑ i, v i := by
    obtain ⟨i,hi⟩ := ha
    exact Finset.sum_pos' (fun j _ => by dsimp [v]; positivity)
      ⟨i, Finset.mem_univ _, mul_pos (by norm_num) (sq_pos_of_ne_zero hi)⟩
  exact SignProbability.positive_probability (μ := μ) (X := fun g => ∑ i, X i g)
    (Finset.measurable_sum _ fun i _ => hm i)
    (by simpa only [pow_one] using hiS 1) (hiS 2) (hiS 4) h1S h2S hp h4S

theorem diagonal_negative {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) :
    1/60 ≤ (Measure.pi (fun _ : ι => gaussianReal 0 1)).real
      {g | ∑ i, a i*((g i)^2-1) < 0} := by
  obtain ⟨i,hi⟩ := ha
  simpa only [neg_mul, Finset.sum_neg_distrib, neg_pos] using
    diagonal_positive (fun j => -a j) ⟨i, neg_ne_zero.mpr hi⟩

/-- In the orthonormal eigenbasis, the actual matrix quadratic form is the
weighted sum of squares, including for repeated or zero eigenvalues. -/
theorem gaussian_eigenbasis_quadratic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (x : Fin n → ℝ) :
    let g : EuclideanSpace ℝ (Fin n) := ∑ i, x i • hH.eigenvectorBasis i
    dotProduct g.ofLp (H.mulVec g.ofLp) = ∑ i, hH.eigenvalues i * (x i)^2 := by
  let V : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let g : EuclideanSpace ℝ (Fin n) := ∑ i, x i • hH.eigenvectorBasis i
  have hV : g.ofLp = V.mulVec x := by
    funext i
    change EuclideanSpace.projₗ i (∑ j, x j • hH.eigenvectorBasis j) = _
    simp [Matrix.mulVec, dotProduct, V, mul_comm]
  have hd : V.transpose * H * V = Matrix.diagonal hH.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, V] using hH.conjStarAlgAut_star_eigenvectorUnitary
  change dotProduct g.ofLp (H.mulVec g.ofLp) = _
  rw [hV, ← Matrix.vecMul_transpose V x, ← Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hd]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

/-- The sign estimate for an arbitrary, possibly singular, real symmetric
matrix with nonnegative trace, tested against the actual standard Gaussian law. -/
theorem gaussian_matrix_sign {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (ht : 0 ≤ H.trace) :
    ENNReal.ofReal (1/60) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n)))
      {g | 0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)} := by
  classical
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let a := hH.eigenvalues
  let S := {g : EuclideanSpace ℝ (Fin n) | 0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)}
  have hS : MeasurableSet S := by
    apply measurableSet_le measurable_const
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hmap := stdGaussian_eq_map_pi_orthonormalBasis hH.eigenvectorBasis
  have heq : (stdGaussian (EuclideanSpace ℝ (Fin n))) S = μ {x | 0 ≤ ∑ i, a i*(x i)^2} := by
    rw [hmap, Measure.map_apply (by fun_prop) hS]
    congr 1
    ext x
    exact iff_of_eq (congrArg (fun t : ℝ => 0 ≤ t) (gaussian_eigenbasis_quadratic H hH x))
  change _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))) S
  rw [heq]
  by_cases ha : ∃ i, a i ≠ 0
  · have hpos := ENNReal.ofReal_le_ofReal (diagonal_positive a ha)
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hpos
    apply hpos.trans (measure_mono _)
    intro x hx
    change 0 < ∑ i, a i * ((x i)^2-1) at hx
    change 0 ≤ ∑ i, a i*(x i)^2
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hx
    have hsum : 0 ≤ ∑ i, a i := hH.trace_eq_sum_eigenvalues ▸ ht
    linarith
  · push Not at ha
    simp [ha, μ]

/-- The centered sign estimate in both strict directions for every nonzero
real symmetric matrix, on the Euclidean standard Gaussian probability space. -/
theorem gaussian_matrix_strict_signs {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hne : H ≠ 0) :
    let q := fun g : EuclideanSpace ℝ (Fin n) => dotProduct g.ofLp (H.mulVec g.ofLp)
    (1/60 ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | H.trace < q g}) ∧
    (1/60 ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | q g < H.trace}) := by
  classical
  let a := hH.eigenvalues
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let q := fun g : EuclideanSpace ℝ (Fin n) => dotProduct g.ofLp (H.mulVec g.ofLp)
  have hqm : Measurable q := by unfold q dotProduct Matrix.mulVec; fun_prop
  have hT : H.trace = ∑ i, a i := hH.trace_eq_sum_eigenvalues
  have htr (x : Fin n → ℝ) : q (∑ i, x i • hH.eigenvectorBasis i) - H.trace =
      ∑ i, a i *((x i)^2-1) := by
    rw [show q (∑ i, x i • hH.eigenvectorBasis i) = ∑ i, a i*(x i)^2 from
      gaussian_eigenbasis_quadratic H hH x, hT]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have hM (S : Set ℝ) (hs : MeasurableSet S) :
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real {g | q g-H.trace ∈ S} =
      μ.real {x | (∑ i, a i*((x i)^2-1)) ∈ S} := by
    simp only [measureReal_def]
    have hm : MeasurableSet {g | q g - H.trace ∈ S} := ((hqm.sub_const H.trace) hs)
    rw [stdGaussian_eq_map_pi_orthonormalBasis hH.eigenvectorBasis, Measure.map_apply (by fun_prop) hm]
    congr 2
    ext x
    exact iff_of_eq (congrArg (fun t : ℝ => t ∈ S) (htr x))
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! hh
    have hz : hH.eigenvalues = 0 := funext hh
    apply hne
    rw [hH.spectral_theorem]
    simp [hz]
  have hp := hM (Ioi 0) measurableSet_Ioi
  have hn := hM (Iio 0) measurableSet_Iio
  simp only [mem_Ioi, sub_pos] at hp
  simp only [mem_Iio, sub_neg] at hn
  change _ ≤ (stdGaussian _).real {g | H.trace < q g} ∧ _ ≤ (stdGaussian _).real {g | q g < H.trace}
  rw [hp,hn]
  exact ⟨diagonal_positive a ha, diagonal_negative a ha⟩

end
end MuonOutlier.QuadraticSign
