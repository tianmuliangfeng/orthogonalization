import MuonOutlier.GridWidth
import MuonOutlier.ContinuumSpectrumLimit
import MuonOutlier.ContinuumPolar
/-! Theorem I.1 for arbitrary varying normalized spectra and the two actual
matrix gain suprema. -/
namespace MuonOutlier.ContinuumMatrix
open MeasureTheory ProbabilityTheory Filter Set Real
open GridSpectrum DyadicSpectrum SpectralSequence SpectralMatrixLimit MatrixBlockObjective
open ContinuumGaussian BlockDual
open scoped Topology BigOperators ENNReal
noncomputable section
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

structure Conclusion (A : ∀ n, Fin n → ℝ) (a : ℝ→ℝ) (B : Budget) (P : ∀ n, Fin n → F n)
    (h2 : MemLp a 2 unitLaw) (hp : ∀ᵐ x ∂unitLaw, 0<a x) (hm : ∫ x, a x ∂unitLaw=1) : Prop where
  sphere_width : FiniteLimit (widthSphere A B P) (sphereValue a B.b)
  gaussian_width : FiniteLimit (widthGaussian A B P)
    (gaussianValue (h2.integrable (by norm_num)) hp hm B.b)
  sphere_ray : FiniteLimit (fun n => ContinuumPolar.ray (ambientSphere n) 1 (B.slope n) (A n) (P n)) 1
  gaussian_ray : FiniteLimit (fun n => ContinuumPolar.ray (stdGaussian (Input (Fin n)))
    (1/sqrt n) (B.slope n) (A n) (P n)) (LargeBudget.polar B.b)
  sphere_mono : Monotone (fun l => angValue (weight l) (mass a l) B.b)
  gaussian_mono : Monotone (fun l => LargeBudget.free (@weight_pos l)
    (@mass_pos a (h2.integrable (by norm_num)) hp l) B.b)
  sphere_blocks : Tendsto (fun l => angValue (weight l) (mass a l) B.b) atTop (𝓝 (sphereValue a B.b))
  gaussian_blocks : Tendsto (fun l => LargeBudget.free (@weight_pos l)
    (@mass_pos a (h2.integrable (by norm_num)) hp l) B.b) atTop
    (𝓝 (gaussianValue (h2.integrable (by norm_num)) hp hm B.b))
  sphere_threshold : sphereValue a B.b = 1 ↔ entropy a ≤ ENNReal.ofReal B.b
  log_finite : Integrable (fun x => log (a x)) unitLaw →
    entropy a = ENNReal.ofReal (-(∫ x, log (a x) ∂unitLaw)/2)
  log_infinite : entropy a = ∞ ↔ ¬ Integrable (fun x => log (a x)) unitLaw
  gaussian_zero : B.b=0 → gaussianValue (h2.integrable (by norm_num)) hp hm B.b = sqrt (∫ x, a x^2 ∂unitLaw)
  gaussian_positive : 0<B.b → ∃! α : ℝ, 0<α ∧ (∫ x, radialRate (profile α (a x)) ∂unitLaw)= B.b ∧
    gaussianValue (h2.integrable (by norm_num)) hp hm B.b = sqrt (∫ x, (a x)^2/profile α (a x) ∂unitLaw)
  gaussian_strict : LargeBudget.polar B.b < gaussianValue (h2.integrable (by norm_num)) hp hm B.b ↔
    ¬ ∃ d : ℝ, a =ᵐ[unitLaw] fun _ => d

/-- Free matrix gains, polar-ray gains, increasing block approximations,
the extended spherical threshold, and both Gaussian regimes. -/
theorem limiting_spectrum (A : ∀ n, Fin n → ℝ) (hA : ∀ n i,0≤A n i)
    (h1 : ∀ᶠ n in atTop, (∑ i, A n i)/(n:ℝ)=1) {a : ℝ→ℝ} (h2 : MemLp a 2 unitLaw)
    (hp : ∀ᵐ x ∂unitLaw,0<a x) (hlim : Tendsto (fun n => size (step (A n)-a)) atTop (𝓝 0))
    (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∃ hm : ∫ x, a x ∂unitLaw = 1, Conclusion A a B P h2 hp hm := by
  have hm := normalized_limit A h2 h1 hlim
  let ha := h2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hS := sphere_level_limit h2 hp hm B.nonneg
  have hG := gaussian_level_limit h2 hp hm B.nonneg
  let D l := approximant a l h2 hp hm
  have hθ l : (D l).theta = weight l := by
    funext j
    simp [D,approximant,data,weight]
  have hs l : (D l).mass = mass a l := rfl
  have hAng l : angValue (D l).theta (D l).mass B.b = angValue (weight l) (mass a l) B.b := by
    rw [hθ,hs]
  have hGa l : LargeBudget.free (D l).theta_pos (D l).mass_pos B.b =
      LargeBudget.free (@weight_pos l) (@mass_pos a ha hp l) B.b := by
    generalize_proofs ht hm' ht' hm''
    congr 1
    exact hθ l
  have hfixed := fixed_level A hA h2 hp hm hlim B P hP
  have hδ := dyadic_error_zero h2 (sqrt (2*π))
  have hr := ContinuumPolar.width_ray_limits (D 0) B A (by simpa only [←Finset.sum_div] using h1) P hP
  have he := entropy_log ha hp hm
  refine ⟨hm,⟨?_,?_,hr.1,hr.2,sphere_free_mono ha hp hm B.nonneg,gaussian_free_mono ha hp B.nonneg,
    hS.1,hG.1,hS.2,he.1,he.2.1,?_,?_,?_⟩⟩
  · apply width_limit (hfixed 0).1.1 hS.1 hδ
    intro l ε hε
    exact hAng l ▸ (hfixed l).1.2 ε hε
  · apply width_limit (hfixed 0).2.1 hG.1 hδ
    intro l ε hε
    exact hGa l ▸ (hfixed l).2.2 ε hε
  · intro hz;simp [gaussianValue,hz]
  · intro hb
    let q := multiplier unitLaw ha hp hm hb
    have hq := multiplier_spec unitLaw ha hp hm hb
    have heq : (∫ x,radialRate (profile (q^2) (a x)) ∂unitLaw)=B.b := by
      simpa only [q,profile_square,budget] using hq.2
    refine ⟨q^2,⟨sq_pos_of_pos hq.1,heq,by simp only [gaussianValue,dite_eq_left hb,q]⟩,?_⟩
    rintro α ⟨hα,hαeq,_⟩
    exact (unique_alpha unitLaw ha hp hm hb).unique ⟨hα,hαeq⟩ ⟨sq_pos_of_pos hq.1,heq⟩
  · rw [hG.2.2]
    apply not_congr
    refine ⟨fun h => ⟨1,h⟩,?_⟩
    rintro ⟨d,hd⟩
    have hh := integral_congr_ae hd
    rw [hm,integral_const,probReal_univ,one_smul] at hh
    simpa only [← hh] using hd
end
end MuonOutlier.ContinuumMatrix
