import MuonOutlier.QuadraticSmallBallTilt
import MuonOutlier.MatchedMatrixInputs

/-! The weighted Gaussian test used for the matching lower correction. -/
namespace MuonOutlier.QuadraticSmallBall
open MeasureTheory ProbabilityTheory Real SphereGain GaussianDirection Moments MatchedMatrix WithLp
open scoped BigOperators ENNReal NNReal
noncomputable section

private def sample {m : ℕ} (w : ℝ × Direction (m+1)) : Space m :=
  (sqrt (m+1:ℕ) * w.1) • w.2.val

private theorem sample_law (m : ℕ) :
    (gaussianCoupling (m+1)).map sample = stdGaussian (Space m) := by
  let c := sqrt (m+1:ℕ)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let M := fun v : Space m => c • v
  have h := congrArg (fun ν : Measure (Space m) => ν.map M) (gaussian_coupling_law m)
  change (Measure.map _ _).map M = (Measure.map _ _).map M at h
  rw [Measure.map_map (by unfold M; fun_prop) (by fun_prop),
    Measure.map_map (by unfold M; fun_prop) (by fun_prop)] at h
  have he : M ∘ (fun y : Space m => (sqrt (m+1:ℕ))⁻¹ • y) = id := by
    funext y
    change c • (c⁻¹ • y) = y
    rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  rw [he,Measure.map_id] at h
  convert! h using 2
  ext w i
  change ((c*w.1)*coord i w.2) = c*(w.1*coord i w.2)
  ring

def rawQuad {n : ℕ} (a : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, a i*(x i)^2

def testPlus {n : ℕ} (a : Fin n → ℝ) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (1+rawQuad a g) 0

theorem rawQuad_measurable {n : ℕ} (a : Fin n → ℝ) : Measurable (rawQuad a) := by
  unfold rawQuad
  fun_prop

theorem testPlus_integrable {n : ℕ} (a : Fin n → ℝ) :
    Integrable (testPlus a) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hM : Measurable (testPlus a) := by unfold testPlus rawQuad; fun_prop
  rw [← map_pi_eq_stdGaussian, integrable_map_measure hM.aestronglyMeasurable (by fun_prop)]
  have hq := (halfQuad_memLp (fun i => 2*a i)).integrable one_le_two
  have hr : (fun x : Fin n → ℝ => rawQuad a (toLp 2 x)) = halfQuad (fun i => 2*a i) := by
    ext g
    simp [rawQuad,halfQuad]
  change Integrable (fun g : Fin n → ℝ => max (1+rawQuad a (toLp 2 g)) 0) _
  have h := ((integrable_const (μ := white (Fin n)) (1:ℝ)).add hq).pos_part
  convert! h using 1
  ext g
  simp only [← hr, Pi.add_apply]

/-- A feasible angular density normalizes the linear moment test. Bounding
the positive part by the cap leaves the unweighted Gaussian integral. -/
theorem feasible_gaussian_test {m : ℕ} (t : Fin (m+1) → ℝ) (ht : ∀ i, 0 < t i)
    (hs : ∑ i, t i = (m+1:ℕ)) (K : ℝ≥0) (f : Direction (m+1) → ℝ)
    (hf : Feasible (uniformSphere (m+1)) (SphereRotation.coords (m+1))
      (Matrix.diagonal (fun i => t i/(m+1:ℕ))) K f) :
    1 ≤ (K:ℝ) * ∫ g, testPlus (fun i => 1-(t i)⁻¹) g ∂stdGaussian (Space m) := by
  let N := ((m+1:ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let s := fun i => 1-(t i)⁻¹
  let ρ := gaussianRadialLaw (m+1)
  let σ := uniformSphere (m+1)
  let μ := ρ.prod σ
  have hρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (show Measurable (@normalRadius (m+1)) by unfold normalRadius; fun_prop).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  obtain ⟨hfi,hfb,hfn,hfm⟩ := hf
  have hR : (∫ r, r^2 ∂ρ)=1 := radial_second _ (by omega)
  have hiR : Integrable (fun r : ℝ => r^2) ρ := by
    by_contra hn
    rw [integral_undef hn] at hR
    norm_num at hR
  let B := fun (i : Fin (m+1)) (z : Direction (m+1)) => f z * coord i z * coord i z
  have hBi (i) : Integrable (B i) σ := (hfm i i).1
  have hBe (i) : (∫ z, B i z ∂σ) = t i / N := by simpa only [Matrix.diagonal_apply_eq] using (hfm i i).2
  let C := fun (i : Fin (m+1)) (w : ℝ × Direction (m+1)) => (N*s i)*(w.1^2*B i w.2)
  have hCi i : Integrable (C i) μ := (hiR.mul_prod (hBi i)).const_mul _
  have hCe i : (∫ w, C i w ∂μ) = t i-1 := by
    dsimp only [C,μ]
    rw [integral_const_mul, integral_prod_mul (fun r : ℝ => r^2) (B i), hR,hBe,one_mul]
    dsimp [s]
    field_simp [hN.ne',(ht i).ne']
  have hiF : Integrable (fun w : ℝ × Direction (m+1) => f w.2) μ := hfi.comp_snd ρ
  have heF : (∫ w : ℝ × Direction (m+1), f w.2 ∂μ)=1 := by
    rw [integral_fun_snd]
    simpa using hfn
  have he (w : ℝ × Direction (m+1)) : f w.2*(1+rawQuad s (sample w)) = f w.2+∑ i, C i w := by
    simp only [rawQuad,sample,PiLp.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt (Nat.cast_nonneg (m+1)),
      mul_add,mul_one,Finset.mul_sum,C,B]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by unfold coord N; ring)
  have htest : (∫ w, f w.2*(1+rawQuad s (sample w)) ∂μ) = 1 := by
    simp_rw [he]
    rw [integral_add hiF (integrable_finsetSum _ (fun i _ => hCi i)), heF, integral_finsetSum _ (fun i _ => hCi i)]
    simp [hCe, Finset.sum_sub_distrib, hs]
  have hmap : MeasurePreserving (@sample m) μ (stdGaussian (Space m)) :=
    ⟨(by unfold sample; fun_prop), sample_law m⟩
  have hint := hmap.integrable_comp_of_integrable (testPlus_integrable s)
  have hb : ∀ᵐ w : ℝ × Direction (m+1) ∂μ, 0 ≤ f w.2 ∧ f w.2 ≤ K :=
    (measurePreserving_snd (μ:=ρ) (ν:=σ)).quasiMeasurePreserving.ae hfb
  have hbound : ∀ᵐ w ∂μ, f w.2*(1+rawQuad s (sample w)) ≤ K*testPlus s (sample w) := by
    filter_upwards [hb] with w hw
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hw.1).trans
      (mul_le_mul_of_nonneg_right hw.2 (le_max_right _ _))
  have hil : Integrable (fun w => f w.2*(1+rawQuad s (sample w))) μ := by
    simp_rw [he]
    exact hiF.add (integrable_finsetSum _ (fun i _ => hCi i))
  have H := integral_mono_ae hil (hint.const_mul (K:ℝ)) hbound
  rw [htest] at H
  change 1 ≤ ∫ w, (K:ℝ)*testPlus s (sample w) ∂μ at H
  rw [integral_const_mul, ← integral_map hmap.measurable.aemeasurable
    (by rw [hmap.map_eq]; exact (testPlus_integrable s).aestronglyMeasurable), hmap.map_eq] at H
  exact H

end
end MuonOutlier.QuadraticSmallBall

