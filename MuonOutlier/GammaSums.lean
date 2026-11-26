import MuonOutlier.BlockProbability
import MuonOutlier.GaussianSquares
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Equal-rate gamma variables add their shapes. -/
namespace MuonOutlier.GammaSums
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

theorem gamma_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure a r) = ∫ x, gammaPDFReal a r x * f x := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul ((measurable_gammaPDFReal _ _).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]

/-- The rate tilt computes the real MGF at every t strictly below the rate. -/
theorem gamma_mgf {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    mgf id (gammaMeasure a r) t = exp (a * log (r / (r-t))) := by
  let q := r-t
  have hq : 0 < q := sub_pos.mpr ht
  have := isProbabilityMeasure_gammaMeasure ha hq
  have hpdf : (∫ x, gammaPDFReal a q x) = 1 := by
    simpa using (gamma_integral ha hq (fun _ => 1)).symm
  have heq (x : ℝ) : gammaPDFReal a r x * exp (t*x) =
      exp (a*log (r/q)) * gammaPDFReal a q x := by
    by_cases hx : 0 ≤ x
    · have h := congrArg ENNReal.toReal (BlockProbability.gamma_density_tilt (a:=a) hr hq hx)
      simp only [gammaPDF, ENNReal.toReal_mul, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _),
        ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hq _), ENNReal.toReal_ofReal (exp_pos _).le] at h
      rw [h, mul_right_comm, ← exp_add, show a * log (r / q) + (q-r)*x + t*x = a * log (r / q) by
        dsimp [q]; ring]
    · simp [gammaPDFReal, hx]
  rw [mgf, gamma_integral ha hr]
  simp only [id_eq, heq, integral_const_mul, hpdf, mul_one]
  rfl

/-- Equality on a common real interval containing zero determines the law
when exponential moments are finite there. Analytic continuation connects
the interval to the imaginary axis, where characteristic functions agree. -/
theorem law_eq_of_subcritical_mgf (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : ℝ) (hr : 0 < r) (heq : ∀ t < r, mgf id μ t = mgf id ν t)
    (hpos : ∀ t < r, 0 < mgf id ν t) : μ = ν := by
  let D : Set ℂ := {z : ℂ | z.re < r}
  have sub (τ : Measure ℝ) [IsProbabilityMeasure τ] (hp : ∀ t < r, 0 < mgf id τ t) :
      D ⊆ {z | z.re ∈ interior (integrableExpSet id τ)} := by
    intro z hz
    change z.re ∈ interior (integrableExpSet id τ)
    apply interior_maximal (t := Iio r) (s := integrableExpSet id τ) _ isOpen_Iio hz
    intro t ht
    exact mgf_pos_iff.mp (hp t ht)
  have hμ := analyticOnNhd_complexMGF (X := id) (μ := μ) |>.mono
    (sub μ (fun t ht => (heq t ht).symm ▸ hpos t ht))
  have hν := analyticOnNhd_complexMGF (X := id) (μ := ν) |>.mono (sub ν hpos)
  have hfReal : ∃ᶠ (t : ℝ) in 𝓝[≠] 0, ((mgf id μ t : ℝ) : ℂ) = (mgf id ν t : ℝ) := by
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t < r := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
    exact (hev.mono (fun t ht => by rw [heq t ht])).frequently
  have hf : ∃ᶠ z : ℂ in 𝓝[≠] 0, complexMGF id μ z = complexMGF id ν z := by
    obtain ⟨xs, hx, hxs⟩ := frequently_iff_seq_forall.mp hfReal
    apply frequently_iff_seq_forall.mpr
    refine ⟨fun i => (xs i : ℂ), ?_, fun i => ?_⟩
    · rw [tendsto_nhdsWithin_iff] at hx ⊢
      exact ⟨by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hx.1,
        hx.2.mono (by intro i hi; simpa using hi)⟩
    · simpa only [complexMGF_ofReal] using hxs i
  have hD : IsPreconnected D :=
    ((convex_Iio r).linear_preimage Complex.reLm).isPreconnected
  have h := hμ.eqOn_of_preconnected_of_frequently_eq hν hD (z₀ := 0) hr hf
  apply Measure.ext_of_charFun
  funext t
  specialize h (show (t:ℂ) * Complex.I ∈ D by simpa [D] using hr)
  simpa [complexMGF, charFun_apply_real, mul_comm, mul_assoc, mul_left_comm] using h

/-- The sum of independent Gamma variables with one common rate has shape
equal to the sum of the coordinate shapes. -/
theorem gamma_sum_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (r : ℝ) (hr : 0 < r) (hlaw : ∀ i, μ.map (X i) = gammaMeasure (a i) r) :
    μ.map (fun ω => ∑ i, X i ω) = gammaMeasure (∑ i, a i) r := by
  classical
  have := hind.isProbabilityMeasure
  have hsum := Finset.sum_pos (s := Finset.univ) (fun i _ => ha i) Finset.univ_nonempty
  have := isProbabilityMeasure_gammaMeasure hsum hr
  have hS : Measurable (fun ω => ∑ i, X i ω) := by fun_prop
  have : IsProbabilityMeasure (μ.map (fun ω => ∑ i, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  apply law_eq_of_subcritical_mgf _ _ r hr
  · intro t ht
    rw [mgf_id_map hS.aemeasurable]
    have hsumfun : (fun ω => ∑ i, X i ω) = ∑ i, X i := by funext ω; simp
    rw [hsumfun]
    rw [hind.mgf_sum hX Finset.univ, gamma_mgf hsum hr ht]
    have hx i : mgf (X i) μ t = exp (a i * log (r/(r-t))) := by
      rw [← mgf_id_map (hX i).aemeasurable, hlaw i, gamma_mgf (ha i) hr ht]
    simp_rw [hx]
    rw [← Real.exp_sum, Finset.sum_mul]
  · intro t ht
    rw [gamma_mgf hsum hr ht]
    exact exp_pos _

/-- A block of k independent N(0,1) coordinates yields Gamma(k/2, 1/2)
after summing their squares. -/
theorem sum_standard_normal_squares {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1) :
    μ.map (fun ω => ∑ i, (X i ω)^2) = gammaMeasure (Fintype.card ι / 2) (1/2) := by
  let g := fun _ : ι => fun x : ℝ => x^2
  have hg (i : ι) : Measurable (g i) := by unfold g; fun_prop
  have hi (i : ι) : μ.map (g i ∘ X i) = gammaMeasure (1/2) (1/2) := by
    rw [← Measure.map_map (hg i) (hX i), hlaw i]
    exact GaussianSquares.square_standard_normal
  have H := gamma_sum_law μ (fun i => g i ∘ X i) (fun i => (hg i).comp (hX i))
    (hind.comp g hg) (fun _ => 1/2) (by intro i; norm_num) (1/2) (by norm_num) hi
  simpa [g, nsmul_eq_mul, div_eq_mul_inv] using H

/-- Dividing a gamma variate by d multiplies its rate by d. -/
theorem gamma_div_law {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) :
    (gammaMeasure a r).map (fun x : ℝ => x/d) = gammaMeasure a (d*r) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure ha (mul_pos hd hr)
  have hm : Measurable (fun x : ℝ => x/d) := by fun_prop
  have : IsProbabilityMeasure ((gammaMeasure a r).map (fun x : ℝ => x/d)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply law_eq_of_subcritical_mgf _ _ _ (mul_pos hd hr)
  · intro t ht
    rw [mgf_id_map hm.aemeasurable]
    have hfun : (fun x : ℝ => x / d) = fun x => d⁻¹ * id x := by funext x; rw [div_eq_inv_mul]; rfl
    have ht' : d⁻¹ * t < r := by rw [← div_eq_inv_mul, div_lt_iff₀ hd]; linarith
    rw [hfun, mgf_const_mul, gamma_mgf ha hr ht', gamma_mgf ha (mul_pos hd hr) ht]
    congr 2
    field_simp [hd.ne', (sub_pos.mpr ht).ne', (sub_pos.mpr ht').ne']
  · intro t ht
    rw [gamma_mgf ha (mul_pos hd hr) ht]
    exact exp_pos _

/-- Exact joint law for normalized energies of a Gaussian vector indexed
by blocks and coordinates within blocks. d is the normalization denominator
(the manuscript uses the total input width). -/
theorem normalized_block_energy_law {J : Type*} [Fintype J] (I : J → Type*)
    [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)] (d : ℝ) (hd : 0 < d) :
    (Measure.pi (fun j => Measure.pi (fun _ : I j => gaussianReal 0 1))).map
      (fun x j => (∑ i : I j, (x j i)^2) / d) =
      Measure.pi (fun j => gammaMeasure (Fintype.card (I j)/2) (d/2)) := by
  classical
  let block := fun j => Measure.pi (fun _ : I j => gaussianReal 0 1)
  let S := fun j => fun x : I j → ℝ => ∑ i, (x i)^2
  have hm (j : J) : Measurable (S j) := by unfold S; fun_prop
  have hs (j : J) : (block j).map (S j) = gammaMeasure (Fintype.card (I j)/2) (1/2) := by
    apply sum_standard_normal_squares (block j) (fun i x => x i) (fun i => measurable_pi_apply i)
    · exact iIndepFun_pi (X := fun _ : I j => id) (fun _ => aemeasurable_id)
    · intro i
      exact (measurePreserving_eval (fun _ : I j => gaussianReal 0 1) i).map_eq
  have hrow (j : J) : (block j).map (fun x => S j x / d) =
      gammaMeasure (Fintype.card (I j)/2) (d/2) := by
    change (block j).map ((fun x : ℝ => x/d) ∘ S j) = _
    rw [← Measure.map_map (by fun_prop) (hm j), hs j,
      gamma_div_law (by positivity) (by norm_num) hd]
    congr 1
    ring
  change (Measure.pi block).map (fun x j => S j (x j) / d) = _
  rw [Measure.pi_map_pi (f := fun j x => S j x / d) (fun j => ((hm j).div_const d).aemeasurable)]
  simp_rw [hrow]

end
end MuonOutlier.GammaSums
