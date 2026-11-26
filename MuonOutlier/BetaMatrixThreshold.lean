import MuonOutlier.BetaMatrixSymmetry

/-! Exact finite-width two-block density cap. -/
namespace MuonOutlier.BetaMatrix
open MeasureTheory ProbabilityTheory SphereGain SphereRotation Moments BetaCutoff Set
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem feasible_energy (A : Finset (Fin n)) (hA : A.Nonempty) (s : ℝ)
    {K : ℝ≥0} {f : Direction n → ℝ} (hf : Feasible (uniformSphere n) (coords n) (blockTarget A s) K f) :
    Integrable (fun z => f z*energy A z) (uniformSphere n) ∧
      (∫ z, f z*energy A z ∂uniformSphere n)=s := by
  have hi (i : Fin n) := (hf.2.2.2 i i).1
  simp only [energy,Finset.mul_sum,sq,← mul_assoc]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ = ∑ i ∈ A, s/A.card := by
      apply Finset.sum_congr rfl
      intro i h
      simpa [coords,blockTarget,h] using (hf.2.2.2 i i).2
    _ = s := by simp [nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)]

/-- Given a tail of mass p and conditional mean s, compare every bounded
density with that tail by testing against U-q. -/
theorem cap_exact (A : Finset (Fin n)) (hA : A.Nonempty) {q s : ℝ} (hqs : q<s)
    (hp : 0<(uniformSphere n).real (energy A ⁻¹' Ici q))
    (hs : (∫ z in energy A ⁻¹' Ici q, energy A z ∂uniformSphere n) =
      (uniformSphere n).real (energy A ⁻¹' Ici q)*s) :
    cap (uniformSphere n) (coords n) (blockTarget A s) =
      ENNReal.ofReal (((uniformSphere n).real (energy A ⁻¹' Ici q))⁻¹) := by
  let μ := uniformSphere n
  let E := energy A ⁻¹' Ici q
  let p := μ.real E
  let K : ℝ≥0 := ⟨p⁻¹,(inv_pos.mpr hp).le⟩
  have hset : MeasurableSet E := (energy_continuous A).measurable measurableSet_Ici
  have hK : (K:ℝ)*p=1 := inv_mul_cancel₀ hp.ne'
  have hco : ∀ {g : Direction n → ℝ}, Continuous g → Integrable g μ := fun {g} hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have ht : (∫ z in E, energy A z ∂μ)=p*s := hs
  let w := (Ici q).indicator (fun _ => (K:ℝ))
  have hw : Measurable w := measurable_const.indicator measurableSet_Ici
  have hweight {g : Direction n → ℝ} (z : Direction n) :
      weight A w z*g z = E.indicator (fun z => (K:ℝ)*g z) z := by
    by_cases hz : z∈E
    · have h : energy A z∈Ici q := hz
      simp [weight,w,E.indicator_of_mem hz,indicator_of_mem h]
    · have h : energy A z∉Ici q := hz
      simp [weight,w,E.indicator_of_notMem hz,indicator_of_notMem h]
  have hwe (z : Direction n) : weight A w z=E.indicator (fun _ => (K:ℝ)) z := by
    simpa using hweight (g:=fun _ => 1) z
  have hf : Integrable (weight A w) μ := by
    simp_rw [show weight A w=E.indicator (fun _ => (K:ℝ)) by funext z; exact hwe z]
    exact (integrable_const _).indicator hset
  have hnorm : (∫ z,weight A w z ∂μ)=1 := by
    simp_rw [hwe]
    rw [integral_indicator hset,setIntegral_const,smul_eq_mul,mul_comm]
    exact hK
  have hm : (∫ z,weight A w z*energy A z ∂μ)=s := by
    simp_rw [hweight]
    rw [integral_indicator hset,integral_const_mul,ht,← mul_assoc,hK,one_mul]
  have hi (i j : Fin n) : Integrable (fun z => weight A w z*coord i z*coord j z) μ := by
    simp only [mul_assoc]
    simp_rw [hweight (g:=fun z => coord i z*coord j z)]
    exact ((hco (by fun_prop : Continuous (fun z : Direction n => coord i z*coord j z))).const_mul (K:ℝ)).indicator hset
  have he := weighted_moments A hw hi hf hnorm s hm
  have hk' : (K:ℝ≥0∞)=ENNReal.ofReal p⁻¹ := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  change cap μ (coords n) (blockTarget A s) = ENNReal.ofReal p⁻¹
  rw [← hk']
  apply le_antisymm
  · apply sInf_le
    refine ⟨K,weight A w,rfl,hf,?_,hnorm,fun i j => ⟨hi i j,he i j⟩⟩
    exact ae_of_all _ fun z => by
      rw [hwe]; by_cases hz : z∈E <;> simp [hz]
  · apply le_sInf
    rintro k ⟨L,f,rfl,hf'⟩
    have ⟨hfU,hfUs⟩ := feasible_energy A hA s hf'
    change Integrable (fun z => f z*energy A z) μ at hfU
    change (∫ z,f z*energy A z ∂μ)=s at hfUs
    have hfn := hf'.2.2.1
    have hbound := hf'.2.1
    have hl : Integrable (fun z => f z*(energy A z-q)) μ := by
      simp only [mul_sub]
      exact hfU.sub (hf'.1.mul_const q)
    have hr : Integrable (E.indicator (fun z => (L:ℝ)*(energy A z-q))) μ :=
      ((hco ((energy_continuous A).sub continuous_const)).const_mul _).indicator hset
    have hpoint : ∀ᵐ z ∂μ, f z*(energy A z-q) ≤ E.indicator (fun z => (L:ℝ)*(energy A z-q)) z := by
      filter_upwards [hbound] with z hz
      by_cases h : z∈E
      · rw [indicator_of_mem h]
        exact mul_le_mul_of_nonneg_right hz.2 (sub_nonneg.mpr h)
      · rw [indicator_of_notMem h]
        exact mul_nonpos_of_nonneg_of_nonpos hz.1 (sub_nonpos.mpr (le_of_not_ge h))
    have h := integral_mono_ae hl hr hpoint
    change (∫ z, f z*(energy A z-q) ∂μ) ≤ ∫ z, E.indicator (fun z => (L:ℝ)*(energy A z-q)) z ∂μ at h
    simp only [mul_sub,integral_sub hfU (hf'.1.mul_const q),integral_mul_const,hfUs,hfn,one_mul,
      integral_indicator hset] at h
    rw [show (∫ z in E, (L:ℝ)*energy A z-L*q ∂μ) = (L:ℝ)*(p*s-p*q) by
      rw [integral_sub ((hco (energy_continuous A)).restrict.const_mul _) (integrable_const _),
        integral_const_mul,ht,setIntegral_const,smul_eq_mul]; dsimp only [p]; ring] at h
    apply ENNReal.coe_le_coe.mpr
    change p⁻¹ ≤ (L:ℝ)
    rw [inv_eq_one_div,div_le_iff₀ hp]
    apply le_of_not_gt
    intro hn
    change (L:ℝ)*p<1 at hn
    nlinarith [mul_pos (sub_pos.mpr hn) (sub_pos.mpr hqs)]

open SpectralBlockLaw

def upperBlock {m : ℕ} {I : Fin 2 → Type*} [Fintype (I 0)]
    (e : (Σ j, I j) ≃ Fin (m+1)) : Finset (Fin (m+1)) :=
  Finset.univ.map ((Function.Embedding.sigmaMk 0).trans e.toEmbedding)

/-- Finite-width part of Proposition D.1 for an arbitrary orthonormal
coordinate partition. The cap uses the full matrix of second moments. -/
theorem exact_threshold {m : ℕ} {I : Fin 2 → Type*} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (e : (Σ j, I j) ≃ Fin (m+1)) {s : ℝ}
    (hmean : (Fintype.card (I 0):ℝ)/(m+1)<s) (hs : s<1) :
    let ν := betaMeasure ((Fintype.card (I 0):ℝ)/2) ((Fintype.card (I 1):ℝ)/2)
    ∃! q, q∈Ioo 0 s ∧ tailMean ν q=s ∧
      cap (uniformSphere (m+1)) (coords (m+1)) (blockTarget (upperBlock e) s) = (ν (Ici q))⁻¹ := by
  let a := (Fintype.card (I 0):ℝ)/2
  let b := (Fintype.card (I 1):ℝ)/2
  let A := upperBlock e
  have ha : 0<a := half_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hb : 0<b := half_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have := isProbabilityMeasureBeta ha hb
  have hsize : Fintype.card (I 0)+Fintype.card (I 1)=m+1 := by
    simpa [Fintype.card_sigma,Fin.sum_univ_two] using Fintype.card_congr e
  have hv : a/(a+b)<s := by
    have hn : ((Fintype.card (I 0):ℝ)+Fintype.card (I 1))=(m:ℝ)+1 := by exact_mod_cast hsize
    have ht : a+b=((m:ℝ)+1)/2 := by dsimp only [a,b]; linarith
    rwa [ht,show a/(((m:ℝ)+1)/2)=(Fintype.card (I 0):ℝ)/((m:ℝ)+1) by dsimp only [a]; field_simp]
  have H : (uniformSphere (m+1)).map (energy A)= betaMeasure a b := by
    convert BetaRatio.sphere_projection e using 1
    congr 1; funext z; simp [A,energy,upperBlock,blockEnergy,coord]
  have hA : A.Nonempty := Finset.univ_nonempty.map
  obtain ⟨q,⟨hq,hroot⟩,huniq⟩ := tailMean_cutoff ha hb hv hs
  have hme : (uniformSphere (m+1)).real (energy A ⁻¹' Ici q) = (betaMeasure a b).real (Ici q) := by
    rw [← H,measureReal_def,measureReal_def,Measure.map_apply (energy_continuous A).measurable measurableSet_Ici]
  have hp := tail_mass ha hb ⟨hq.1.le,hq.2.trans hs⟩
  have hmoment : (∫ z in energy A ⁻¹' Ici q, energy A z ∂uniformSphere (m+1)) =
      (uniformSphere (m+1)).real (energy A ⁻¹' Ici q)*s := by
    rw [hme,← setIntegral_map (f:=fun x:ℝ => x) measurableSet_Ici (by fun_prop) (energy_continuous A).measurable.aemeasurable,H]
    exact ((div_eq_iff hp.ne').mp hroot).trans (mul_comm ..)
  have hc := cap_exact A hA hq.2 (hme.symm ▸ hp) hmoment
  rw [hme,ENNReal.ofReal_inv_of_pos hp,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hc
  exact ⟨q,⟨hq,hroot,hc⟩,fun x hx => huniq x ⟨hx.1,hx.2.1⟩⟩

end
end MuonOutlier.BetaMatrix

