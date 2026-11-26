import MuonOutlier.QuadraticIntervalTilt
import MuonOutlier.GammaSums

/-! Coordinate slices, one large positive coefficient, and a pair of
positive coefficients for the C.2 upper bound. -/
namespace MuonOutlier.QuadraticInterval
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal Topology
variable {ι : Type*} [Fintype ι]

noncomputable instance normals_probability : IsProbabilityMeasure (normals ι) := by unfold normals;infer_instance

/-- If every slice in one independent coordinate block has mass at most C,
the full event has the same upper bound. -/
theorem slices (p : ι → Prop) [DecidablePred p] {E : Set (ι → ℝ)} (hE : MeasurableSet E)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y : {i // ¬p i} → ℝ, (normals {i // p i}).real
      {x | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm (x,y) ∈ E} ≤ C) :
    (normals ι).real E ≤ C := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let A := normals {i // p i}
  let B := normals {i // ¬p i}
  have he : (A.prod B).map e.symm = normals ι :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) p).symm.map_eq
  have h : (normals ι) E ≤ ENNReal.ofReal C := by
    rw [← he,Measure.map_apply e.symm.measurable hE,Measure.prod_apply_symm (e.symm.measurable hE)]
    calc
      _ ≤ ∫⁻ _ : {i // ¬p i} → ℝ, ENNReal.ofReal C ∂B := by
        apply lintegral_mono; intro y
        change A {x | e.symm (x,y) ∈ E} ≤ _
        rw [← ENNReal.ofReal_toReal (measure_ne_top A _)]
        exact ENNReal.ofReal_le_ofReal (hb y)
      _ = _ := by simp [B]
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [Measure.real,ENNReal.toReal_ofReal hC] using hR

theorem raw_split (p : ι → Prop) [DecidablePred p] (a : ι → ℝ)
    (x : {i // p i} → ℝ) (y : {i // ¬p i} → ℝ) :
    raw a ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm (x,y)) =
      raw (fun i : {i // p i} => a i) x + raw (fun i : {i // ¬p i} => a i) y := by
  let g := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm (x,y)
  have h := Fintype.sum_subtype_add_sum_subtype p (fun i => a i*(g i)^2)
  change (∑ i, a i*(g i)^2) = _
  rw [← h]
  unfold raw
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    change a i.val*(dite (p i.val) _ _)^2 = _
    simp [i.property]
  · apply Finset.sum_congr rfl; intro i _
    change a i.val*(dite (p i.val) _ _)^2 = _
    simp [i.property]

/-- Adding independent remaining coordinates does not raise the largest
unit interval probability. -/
theorem add_remaining (p : ι → Prop) [DecidablePred p] (a : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t : ℝ, (normals {i // p i}).real {x | raw (fun i : {i // p i} => a i) x ∈ Icc t (t+1)} ≤ C)
    (t : ℝ) : (normals ι).real {g | raw a g ∈ Icc t (t+1)} ≤ C := by
  apply slices p ((raw_measurable a) measurableSet_Icc) hC
  intro y
  let v := raw (fun i : {i // ¬p i} => a i) y
  apply le_trans _ (hb (t-v))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change raw a _ ∈ Icc t (t+1) at hx
  rw [raw_split] at hx
  have hlo := hx.1; have hhi := hx.2
  change _ ≤ raw _ x+v at hlo
  change raw _ x+v ≤ _ at hhi
  exact ⟨by linarith,by linarith⟩

/-- One standard normal squared has a bounded density on [1/4,∞).
Scaling the input interval gives a bound linear in its length. -/
theorem single_interval {a v : ℝ} (ha : 0 < a) (hv : a/4 ≤ v) :
    (gaussianReal 0 1).real {g | a*g^2 ∈ Icc v (v+1)} ≤ 4/a := by
  have hv' : 0 < v := (by linarith : 0<a/4).trans_le hv
  let l := sqrt (v/a)
  let u := sqrt ((v+1)/a)
  have hl : 1/2 ≤ l := by
    have h := sqrt_le_sqrt ((le_div_iff₀ ha).mpr (show (1/2:ℝ)^2*a ≤ v by linarith))
    simpa [l] using h
  have hsq : u^2-l^2 = 1/a := by
    unfold u l
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (div_pos hv' ha).le]; ring
  have hul : l ≤ u := sqrt_le_sqrt ((div_le_div_iff_of_pos_right ha).mpr (by linarith))
  have hgap : u-l ≤ 2/a := by
    have hu : 0 ≤ u := sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hul),mul_nonneg hu (sub_nonneg.mpr hul),show 2/a=2*(1/a) by ring]
  have hsub : {g : ℝ | a*g^2 ∈ Icc v (v+1)} ⊆ Icc l u ∪ Icc (-u) (-l) := by
    intro g hg
    have h1 : v/a ≤ g^2 := (div_le_iff₀ ha).mpr (by linarith [hg.1] : v ≤ g^2*a)
    have h2 : g^2 ≤ (v+1)/a := (le_div_iff₀ ha).mpr (by linarith [hg.2])
    have h3 := sqrt_le_sqrt h1; have h4 := sqrt_le_sqrt h2
    rw [Real.sqrt_sq_eq_abs] at h3 h4
    rcases le_or_gt 0 g with hp | hn
    · exact Or.inl (by simpa [l,u,abs_of_nonneg hp] using And.intro h3 h4)
    · rw [abs_of_neg hn] at h3 h4; exact Or.inr ⟨by linarith,by linarith⟩
  have hpdf t : gaussianPDFReal 0 1 t ≤ 1 := by
    unfold gaussianPDFReal; simp only [NNReal.coe_one,mul_one,sub_zero]
    have h1 : 1 ≤ sqrt (2*π) := by
      have h := sqrt_le_sqrt (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*π); simpa using h
    exact (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by nlinarith [sq_nonneg t] : -t^2/2 ≤ 0)) (by positivity)).trans
      (by simpa using inv_le_one_of_one_le₀ h1)
  have hdom {c d : ℝ} (h : c ≤ d) : (gaussianReal 0 1).real (Icc c d) ≤ d-c := by
    rw [Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    calc
      _ ≤ ∫ (_:ℝ) in Icc c d, (1:ℝ) := integral_mono (integrable_gaussianPDFReal 0 1).restrict
        (integrableOn_const (hs := by simp)) hpdf
      _ = _ := by simp [Real.volume_real_Icc_of_le h]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith [hdom hul,hdom (neg_le_neg hul),show 4/a=2*(2/a) by ring]))

theorem two_equal_interval (hcard : Fintype.card ι = 2) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    (normals ι).real {g | raw (fun _ : ι => R) g ∈ Icc t (t+1)} ≤ 1/R := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcard]; norm_num)
  let X := fun (i : ι) (g : ι → ℝ) => g i
  let Y := fun g : ι → ℝ => ∑ i, (g i)^2
  have hlaw := GammaSums.sum_standard_normal_squares (normals ι) X (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id.aemeasurable))
    (fun i => (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq)
  rw [hcard] at hlaw
  norm_num only [Nat.cast_ofNat,div_self (two_ne_zero : (2:ℝ)≠0)] at hlaw
  let I := Icc (t/R) ((t+1)/R)
  have hE : {g | raw (fun _ : ι => R) g ∈ Icc t (t+1)} = Y ⁻¹' I := by
    ext g
    change (t ≤ ∑ i, R*(g i)^2) ∧ (∑ i, R*(g i)^2) ≤ t+1 ↔ t/R ≤ Y g ∧ Y g ≤ (t+1)/R
    rw [← Finset.mul_sum,div_le_iff₀ hR,le_div_iff₀ hR,mul_comm R]
  have hpdf x : gammaPDF 1 (1/2) x ≤ 1 := by
    by_cases h : 0 ≤ x
    · rw [gammaPDF_of_nonneg h,← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [rpow_one,Gamma_one,div_one,sub_self,rpow_zero,mul_one]
      have ht := exp_le_one_iff.mpr (by linarith : -(1/2*x) ≤ 0)
      linarith
    · rw [gammaPDF_of_neg (lt_of_not_ge h)];exact bot_le
  have hy : Measurable Y := by dsimp [Y];fun_prop
  change (normals ι).map Y = gammaMeasure 1 (1/2) at hlaw
  rw [hE,Measure.real,← Measure.map_apply hy measurableSet_Icc,hlaw,gammaMeasure,withDensity_apply _ measurableSet_Icc]
  have hM := lintegral_mono (μ := volume.restrict I) hpdf
  rw [lintegral_one,Measure.restrict_apply_univ] at hM
  apply (ENNReal.toReal_mono (by dsimp [I];rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top) hM).trans
  change volume.real (Icc (t/R) ((t+1)/R)) ≤ _
  rw [Real.volume_real_Icc_of_le ((div_le_div_iff_of_pos_right hR).mpr (by linarith))]
  linarith only [show (t+1)/R-t/R = 1/R by ring]

/-- Two positive coefficients both at least d give a global translated
interval bound 1/d. Enlarge the two variances to a common energy R;
their radial sum is exactly Gamma(1,1/2). -/
theorem two_positive_interval (hcard : Fintype.card ι = 2) {a : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (ha : ∀ i, d ≤ a i) (t : ℝ) :
    (normals ι).real {g | raw a g ∈ Icc t (t+1)} ≤ 1/d := by
  classical
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcard]; norm_num)
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  let R := a j
  have hp i := hd.trans_le (ha i)
  have hR : 0 < R := hp j
  let k := fun i => sqrt (R/a i)
  have hk i : 0 < k i := sqrt_pos_of_pos (div_pos hR (hp i))
  have hks i : (k i)^2 = R/a i := Real.sq_sqrt (div_pos hR (hp i)).le
  have hks1 i : 1 ≤ (k i)^2 := (one_le_div (hp i)).mpr (hmax i (Finset.mem_univ i)) |>.trans_eq (hks i).symm
  have hlog i : log (k i) ≤ log (R/d)/2 := by
    rw [show log (k i) = log (R/a i)/2 from Real.log_sqrt (div_pos hR (hp i)).le]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.log_le_log (div_pos hR (hp i)) (div_le_div_of_nonneg_left hR.le hd (ha i))
  have hcmp := compare_variances k hk (E := {g | raw a g ∈ Icc t (t+1)}) ((raw_measurable a) measurableSet_Icc) (C := log (R/d)) (by
    intro x _
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show log (k i)+(1/(k i)^2-1)*(x i)^2/2 ≤ log (R/d)/2 by
      have h1 := (div_le_one (sq_pos_of_pos (hk i))).mpr (hks1 i)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sq_nonneg (x i)),hlog i])
    simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat] at H
    linarith)
  have hval (g : ι → ℝ) : raw a (fun i => k i*g i) = raw (fun _ => R) g := by
    apply Finset.sum_congr rfl;intro i _
    rw [mul_pow,hks];field_simp [(hp i).ne']
  have hs : {g | (fun i => k i*g i) ∈ {w | raw a w ∈ Icc t (t+1)}} = {g | raw (fun _ => R) g ∈ Icc t (t+1)} := by
    ext g;change raw a (fun i => k i*g i) ∈ Icc t (t+1) ↔ raw (fun _ => R) g ∈ Icc t (t+1);rw [hval]
  rw [hs,Real.exp_log (div_pos hR hd)] at hcmp
  apply hcmp.trans ((mul_le_mul_of_nonneg_left (two_equal_interval hcard hR t) (div_pos hR hd).le).trans _)
  exact le_of_eq (by field_simp [hR.ne',hd.ne'])

end MuonOutlier.QuadraticInterval
