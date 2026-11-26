import MuonOutlier.BetaTailIntegrals
import Mathlib.Probability.ConditionalProbability

/-! Uniform finite-shape bounds for the first conditional excess. -/
namespace MuonOutlier.BetaTail
open MeasureTheory ProbabilityTheory Filter Set Real BetaCutoff
open scoped ENNReal Topology
noncomputable section

def lip (δ : ℝ) := 1/δ^2+2/δ^4

theorem cfun_bounds {δ θ q x : ℝ} (hδ : 0<δ) (hsep : δ≤q-θ) (hq : 0≤q) (hx : x∈Icc q 1) :
    0≤cfun θ x ∧ cfun θ x≤1/δ^2 := by
  have ht : 0≤x := hq.trans hx.1
  have hden : δ^2≤(x-θ)^2 := by gcongr; linarith [hx.1]
  refine ⟨div_nonneg (mul_nonneg ht (sub_nonneg.mpr hx.2)) (sq_nonneg _),?_⟩
  apply div_le_div₀ (by norm_num) _ (sq_pos_of_pos hδ) hden
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hx.2) hx.2).trans (by linarith)

theorem cfun_lip {δ θ q x : ℝ} (hδ : 0<δ) (hθ : 0≤θ) (hsep : δ≤q-θ)
    (hq : 0≤q) (hx : x∈Icc q 1) : |cfun θ x-cfun θ q| ≤ lip δ*(x-q) := by
  let A := x-θ
  let B := q-θ
  have hB : 0<B := hδ.trans_le hsep
  have hA : 0<A := hB.trans_le (by dsimp only [A,B]; linarith [hx.1])
  have hAB : B≤A := by dsimp only [A,B]; linarith [hx.1]
  have hfact : cfun θ x-cfun θ q=(x-q)*((1-x-q)/A^2-q*(1-q)*(A+B)/(A^2*B^2)) := by
    unfold cfun
    change x*(1-x)/A^2-q*(1-q)/B^2=_
    field_simp [hA.ne',hB.ne']
    dsimp only [A,B]; ring
  have h1 : |(1-x-q)/A^2| ≤ 1/δ^2 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg A)]
    apply div_le_div₀ zero_le_one _ (sq_pos_of_pos hδ) (by gcongr; exact hsep.trans hAB)
    rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
  have hnum : 0≤q*(1-q)*(A+B) := by
    have : 0≤1-q := sub_nonneg.mpr (hx.1.trans hx.2)
    positivity
  have h2 : |q*(1-q)*(A+B)/(A^2*B^2)| ≤ 2/δ^4 := by
    rw [abs_of_nonneg (div_nonneg hnum (by positivity))]
    apply div_le_div₀ (by norm_num) _ (pow_pos hδ _) _
    · apply (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (sub_nonneg.mpr (hx.1.trans hx.2))
          (hx.1.trans hx.2)).trans (by linarith : 1-q≤1))
          (add_nonneg hA.le hB.le)).trans
      dsimp only [A,B]; linarith [hx.1,hx.2]
    · rw [show δ^4=δ^2*δ^2 by ring]
      gcongr
      · exact hsep.trans hAB
  rw [hfact,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.1),mul_comm (x-q)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hx.1)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem tail_estimates {a b q δ : ℝ} (ha : 1<a) (hb : 1<b) (hq : q∈Ioo 0 1)
    (hδ : 0<δ) (hsep : δ≤q-shape a b) :
    let e := tailMean (betaMeasure a b) q-q
    0≤e ∧ e≤1/((a+b)*δ^2) ∧
      |(a+b)*e-q*(1-q)/(q-shape a b)|≤lip δ/((a+b)*δ^2) := by
  let μ := betaMeasure a b
  let θ := shape a b
  let E := Ici q
  let ν := cond μ E
  let excess := tailMean μ q-q
  have ha' := zero_lt_one.trans ha
  have hb' := zero_lt_one.trans hb
  have hD := add_pos ha' hb'
  have hθ : 0<θ := div_pos ha' hD
  have hθq : θ<q := by linarith
  have hqθ : 0<q-θ := sub_pos.mpr hθq
  have hq1 : q-θ≤1 := by linarith [hq.2]
  have := isProbabilityMeasureBeta ha' hb'
  have hp : 0<μ.real E := tail_mass ha' hb' ⟨hq.1.le,hq.2⟩
  have := cond_isProbabilityMeasure (μ:=μ) (s:=E) (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hν : ∀ᵐ x ∂ν,x∈Icc q 1 := (ae_cond_mem (μ:=μ) measurableSet_Ici).and
    (cond_absolutelyContinuous.ae_le ((support_ae a b).mono (fun _ h=>h.2.le)))
  have avg (f : ℝ → ℝ) : (∫ x,f x ∂ν)=(∫ x in E,f x ∂μ)/μ.real E := by
    simp [ν,ProbabilityTheory.cond,integral_smul_measure,measureReal_def,smul_eq_mul,div_eq_inv_mul]
  have hi : Integrable (fun x:ℝ=>x) ν := by
    apply (integrable_const (μ:=ν) (1:ℝ)).mono' (by fun_prop)
    exact hν.mono fun x hx => by simpa [Real.norm_eq_abs,abs_of_pos (hq.1.trans_le hx.1)] using hx.2
  have he : (∫ x,x-q ∂ν)=excess := by
    rw [integral_sub hi (integrable_const q),integral_const,probReal_univ,one_smul,avg]
    rfl
  have hc (x:ℝ) (hx:x∈Icc q 1) : 0≤cfun θ x ∧ cfun θ x≤1/δ^2 := cfun_bounds hδ hsep hq.1.le hx
  have ci : Integrable (cfun θ) ν := by
    apply (integrable_const (μ:=ν) (1/δ^2)).mono' (show Measurable (cfun θ) by unfold cfun; fun_prop).aestronglyMeasurable
    exact hν.mono fun x hx => by simpa [Real.norm_eq_abs,abs_of_nonneg (hc x hx).1] using (hc x hx).2
  have H : (a+b)*excess=(q-θ)*(∫ x,cfun θ x ∂ν) := by
    rw [← he,avg,avg]
    have h := excess_identity ha hb hq hθq
    change (a+b)*(∫ x in E,x-q ∂μ)=(q-θ)*(∫ x in E,cfun θ x ∂μ) at h
    field_simp [hp.ne']
    exact h
  have e0 : 0≤excess := he ▸ integral_nonneg_of_ae (hν.mono fun _ hx=> sub_nonneg.mpr hx.1)
  have hc0 := integral_nonneg_of_ae (hν.mono (fun x hx=>(hc x hx).1))
  have hc1 : (∫ x,cfun θ x ∂ν)≤1/δ^2 := by
    simpa using integral_mono_ae ci (integrable_const (1/δ^2)) (hν.mono (fun x hx=>(hc x hx).2))
  have upper : excess≤1/((a+b)*δ^2) := by
    rw [show 1/((a+b)*δ^2)=(1/δ^2)/(a+b) by field_simp,le_div_iff₀ hD,mul_comm, H]
    exact (mul_le_of_le_one_left hc0 hq1).trans hc1
  have hLip0 : 0≤lip δ := by unfold lip; positivity
  have hd : |(∫ x,cfun θ x ∂ν)-cfun θ q|≤lip δ*excess := by
    have diff : (∫ x,cfun θ x-cfun θ q ∂ν)=(∫ x,cfun θ x ∂ν)-cfun θ q := by
      rw [integral_sub ci (integrable_const _),integral_const,probReal_univ,one_smul]
    rw [← diff,← he,← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    exact integral_mono_ae (ci.sub (integrable_const _)).abs ((hi.sub (integrable_const _)).const_mul _)
      (hν.mono fun x hx=>cfun_lip hδ hθ.le hsep hq.1.le hx)
  refine ⟨e0,upper,?_⟩
  change |(a+b)*excess-q*(1-q)/(q-θ)|≤_
  rw [H,show q*(1-q)/(q-θ)=(q-θ)*cfun θ q by unfold cfun; field_simp [hqθ.ne'],
    ← mul_sub,abs_mul, abs_of_pos hqθ]
  calc
    _ ≤ lip δ*excess := (mul_le_of_le_one_left (abs_nonneg _) hq1).trans hd
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left upper hLip0

end
end MuonOutlier.BetaTail

