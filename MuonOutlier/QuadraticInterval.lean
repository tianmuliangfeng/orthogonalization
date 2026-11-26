import MuonOutlier.QuadraticIntervalSlices

/-! Dominant-coordinate decomposition and the one-sided interval bound of C.2. -/
namespace MuonOutlier.QuadraticInterval
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal Topology
variable {ι : Type*} [Fintype ι]

def center (a g : ι → ℝ) := raw a g-∑ i, a i

theorem center_sum (a g : ι → ℝ) : center a g = ∑ i, a i*((g i)^2-1) := by
  simp only [center,raw,mul_sub,mul_one,Finset.sum_sub_distrib]

noncomputable def rest (j : ι) (a : ι → ℝ) (i : ι) := by classical exact if i=j then 0 else a i

theorem center_split (a g : ι → ℝ) (j : ι) :
    center a g = a j*((g j)^2-1)+center (rest j a) g := by
  classical
  rw [center_sum,center_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add (s := Finset.univ) (fun i => rest j a i*((g i)^2-1)) (Finset.mem_univ j)]
  simp only [rest,ite_true,zero_mul,add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi; simp [(Finset.mem_erase.mp hi).1]

theorem rest_squared_le (a : ι → ℝ) (j : ι) : (∑ i, (rest j a i)^2) ≤ ∑ i, (a i)^2 := by
  classical
  apply Finset.sum_le_sum; intro i _
  by_cases h : i=j <;> simp [rest,h,sq_nonneg]

/-- On residual values no greater than half the leading coefficient,
the singular endpoint of its chi-square density lies below the interval. -/
theorem dominant_good (a : ι → ℝ) (j : ι) (haj : 4 ≤ a j) (x : ℝ) (hx : -1 ≤ x) :
    (normals ι).real {g | center a g ∈ Icc x (x+1) ∧ center (rest j a) g ≤ a j/2} ≤ 4/a j := by
  classical
  let p := fun i => i=j
  let : Fintype (Subtype p) := Subtype.fintype p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  have hpos : 0 < a j := by linarith
  have hM (c : ι → ℝ) : Measurable (center c) := (raw_measurable c).sub measurable_const
  apply slices p ((hM a measurableSet_Icc).inter (measurableSet_le (hM _) measurable_const)) (by positivity)
  intro y
  let b := rest j a
  let s := raw (fun i : {i // ¬p i} => b i) y - ∑ i, b i
  have hs (z : {i // p i} → ℝ) : center b (e.symm (z,y)) = s := by
    unfold center
    rw [raw_split]
    have hzero : raw (fun i : {i // p i} => b i) z = 0 := by
      unfold raw;apply Finset.sum_eq_zero;intro i _
      simp [b,rest,show i.val=j from i.property]
    change raw (fun i : {i // p i} => b i) z + raw (fun i : {i // ¬p i} => b i) y - (∑ i, b i) = s
    rw [hzero,zero_add]
  let i0 : {i // p i} := ⟨j,rfl⟩
  have hcoord (z : {i // p i} → ℝ) : e.symm (z,y) j = z i0 := by
    change dite (j=j) _ _ = _;simp [i0]
  let v := x + a j - s
  by_cases hsmall : s ≤ a j/2
  · have hv : a j/4 ≤ v := by dsimp [v];linarith
    let T := {z : ℝ | a j*z^2 ∈ Icc v (v+1)}
    have hT : MeasurableSet T := (show Measurable (fun z : ℝ => a j*z^2) by fun_prop) measurableSet_Icc
    have hsub : {z : {i // p i} → ℝ | e.symm (z,y) ∈ {g | center a g ∈ Icc x (x+1) ∧ center b g ≤ a j/2}} ⊆
        Function.eval i0 ⁻¹' T := by
      intro z hz
      have hh := hz.1
      rw [center_split a _ j, hcoord,hs] at hh
      have hlo := hh.1;have hhi := hh.2
      change x ≤ a j*((z i0)^2-1)+s at hlo
      change a j*((z i0)^2-1)+s ≤ x+1 at hhi
      exact ⟨by dsimp [v];linarith,by dsimp [v];linarith⟩
    apply (measureReal_mono hsub (measure_ne_top _ _)).trans
    have hme := (measurePreserving_eval (fun _ : {i // p i} => gaussianReal 0 1) i0).measure_preimage hT.nullMeasurableSet
    unfold Measure.real
    exact (congrArg ENNReal.toReal hme).trans_le (single_interval hpos hv)
  · have he : {z : {i // p i} → ℝ | e.symm (z,y) ∈ {g | center a g ∈ Icc x (x+1) ∧ center b g ≤ a j/2}} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz; exact hsmall ((hs z) ▸ hz.2)
    change (normals _).real {z | e.symm (z,y) ∈ {g | center a g ∈ Icc x (x+1) ∧ center b g ≤ a j/2}} ≤ _
    rw [he,measureReal_empty];positivity

/-- An exponential factor with the paper's normalization is bounded
uniformly after paying the characteristic residual scale. -/
theorem exp_tilt_bound {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    exp (1-a/(16*r)) ≤ 16*r/a := by
  have hp : 0 < a/(16*r) := by positivity
  have h := Real.log_le_sub_one_of_pos hp
  have h' := Real.exp_le_exp.mpr (show 1-a/(16*r) ≤ -log (a/(16*r)) by linarith)
  simpa [Real.exp_neg,Real.exp_log hp] using h'

/-- Removal of the original residual cost by a positive diagonal variance
tilt. On the residual tail its likelihood ratio is exponentially small. -/
theorem dominant_tail_tilt (a : ι → ℝ) (j : ι) {r : ℝ} (hr : 0 < r) (hs : ∑ i, (rest j a i)^2 = r^2)
    (x : ℝ) :
    let b := rest j a
    let t := 1/(8*r)
    let k := fun i => (sqrt (1-2*t*b i))⁻¹
    let c := fun i => a i*(k i)^2
    (normals ι).real {g | center a g ∈ Icc x (x+1) ∧ a j/2 < center b g} ≤
      exp (1-a j/(16*r))*(normals ι).real {g | raw c g ∈ Icc (x+∑ i, a i) (x+∑ i, a i+1)} := by
  let b := rest j a
  let t := 1/(8*r)
  let k := fun i => (sqrt (1-2*t*b i))⁻¹
  let c := fun i => a i*(k i)^2
  let E := {g | center a g ∈ Icc x (x+1) ∧ a j/2 < center b g}
  have hM (c : ι → ℝ) : Measurable (center c) := (raw_measurable c).sub measurable_const
  have hE : MeasurableSet E := (hM a measurableSet_Icc).inter (measurableSet_lt measurable_const (hM b))
  have hk (g) := residual_likelihood (a := b) hr (t := t) rfl hs g
  have hh := compare_variances k (hk (fun _ => 0)).1 hE (C := 1-a j/(16*r)) (by
    intro g hg
    have h := (hk g).2
    rw [← center_sum b] at h
    have ht : 0 < t := by dsimp [t];positivity
    have hcut := mul_le_mul_of_nonneg_left hg.2.le ht.le
    have he : t*(a j/2) = a j/(16*r) := by dsimp [t];ring
    linarith)
  have hid (g : ι → ℝ) : raw a (fun i => k i*g i) = raw c g := by
    apply Finset.sum_congr rfl;intro i _;dsimp [c];ring
  apply hh.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (exp_pos _).le)
  intro g hg
  have h := hg.1
  change raw a (fun i => k i*g i) - (∑ i, a i) ∈ Icc x (x+1) at h
  rw [hid] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

/-- Translate a centered quadratic form to its uncentered counterpart. -/
theorem center_interval (a : ι → ℝ) (x : ℝ) :
    {g | center a g ∈ Icc x (x+1)} =
      {g | raw a g ∈ Icc (x+∑ i, a i) ((x+∑ i, a i)+1)} := by
  ext g
  change x ≤ raw a g - (∑ i, a i) ∧ raw a g - (∑ i, a i) ≤ x+1 ↔
    x+(∑ i, a i) ≤ raw a g ∧ raw a g ≤ x+(∑ i, a i)+1
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Reduction of C.2 to the large tilted-residual translated interval
estimate. The other cases include F=0, zero residual, and both sizes
of nonzero residual. -/
theorem one_sided_reduction (a : ι → ℝ) (ha : ∀ i, -1 ≤ a i) (x : ℝ) (hx : -1 ≤ x)
    (htilt : ∀ (j : ι) (r : ℝ), 16 < r → r/4 ≤ a j → (∑ i, (rest j a i)^2) = r^2 →
      ∀ v : ℝ, let t := 1/(8*r)
        let k := fun i => (sqrt (1-2*t*rest j a i))⁻¹
        let c := fun i => a i*(k i)^2
        (normals ι).real {g | raw c g ∈ Icc v (v+1)} ≤ 10/r) :
    (normals ι).real {g | center a g ∈ Icc x (x+1)} ≤ 2048/(1+sqrt (∑ i, a i^2)) := by
  classical
  let F := sqrt (∑ i, a i^2)
  have hF0 : 0 ≤ F := sqrt_nonneg _
  have hFsq : ∑ i, a i^2 = F^2 := (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm
  have hden : 0 < 1+F := by linarith
  change _ ≤ 2048/(1+F)
  by_cases hsmall : F ≤ 256
  · exact measureReal_le_one.trans ((le_div_iff₀ hden).mpr (by linarith))
  have hF : 256 < F := lt_of_not_ge hsmall
  have hFp : 0 < F := by linarith
  by_cases hspread : ∀ i, |a i| ≤ F/4
  · rw [center_interval]
    apply (spread_interval hFp hFsq (fun i => (hspread i).trans (by linarith)) _).trans
    apply (div_le_div_iff₀ hFp hden).mpr;linarith
  push Not at hspread
  obtain ⟨j,hj⟩ := hspread
  have haj : F/4 < a j := by
    rcases le_or_gt 0 (a j) with h | h
    · simpa only [abs_of_nonneg h] using hj
    · rw [abs_of_neg h] at hj;linarith [ha j]
  have hapos : 0 < a j := by linarith
  let b := rest j a
  let r := sqrt (∑ i, b i^2)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hrsq : ∑ i, b i^2 = r^2 := (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm
  have hrF : r ≤ F := (sq_le_sq₀ hr0 hF0).mp (by rw [← hrsq,← hFsq];exact rest_squared_le _ _)
  let E := {g | center a g ∈ Icc x (x+1)}
  let G := {g | center a g ∈ Icc x (x+1) ∧ center b g ≤ a j/2}
  let H := {g | center a g ∈ Icc x (x+1) ∧ a j/2 < center b g}
  have hgood : (normals ι).real G ≤ 4/a j := dominant_good a j (by linarith) x hx
  have hbad : (normals ι).real H ≤ 256/a j := by
    rcases eq_or_lt_of_le hr0 with hrz | hr
    · have hz : ∀ i, b i=0 := by
        have hh : ∑ i, b i^2=0 := by rw [hrsq,← hrz];norm_num
        intro i
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (b k))).mp hh i (Finset.mem_univ i))
      have hcent (g : ι → ℝ) : center b g=0 := by simp [center,raw,hz]
      have he : H=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro g hg
        have := hg.2;rw [hcent] at this;linarith
      rw [he,measureReal_empty];positivity
    · let t := 1/(8*r)
      let k := fun i => (sqrt (1-2*t*b i))⁻¹
      let c := fun i => a i*(k i)^2
      let v := x+∑ i, a i
      let M := (normals ι).real {g | raw c g ∈ Icc v (v+1)}
      have hT : (normals ι).real H ≤ exp (1-a j/(16*r))*M := dominant_tail_tilt a j hr hrsq x
      have he := exp_tilt_bound hapos hr
      by_cases h16 : r ≤ 16
      · apply hT.trans
        calc
          _ ≤ (16*r/a j)*1 := mul_le_mul_of_nonneg he measureReal_le_one (exp_pos _).le zero_le_one
          _ ≤ _ := by rw [mul_one];apply div_le_div_of_nonneg_right _ hapos.le;linarith
      · have hM : M ≤ 10/r := htilt j r (lt_of_not_ge h16) (by linarith) hrsq v
        apply hT.trans
        calc
          _ ≤ (16*r/a j)*(10/r) := mul_le_mul_of_nonneg he hM (exp_pos _).le (by positivity)
          _ = 160/a j := by field_simp [hr.ne',hapos.ne'];ring
          _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hapos.le
  have hsub : E ⊆ G ∪ H := fun g hg => (le_or_gt (center b g) (a j/2)).elim (fun h => Or.inl ⟨hg,h⟩) (fun h => Or.inr ⟨hg,h⟩)
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le G H).trans ((add_le_add hgood hbad).trans _))
  rw [← add_div]
  apply (div_le_div_iff₀ hapos hden).mpr
  linarith

end MuonOutlier.QuadraticInterval
