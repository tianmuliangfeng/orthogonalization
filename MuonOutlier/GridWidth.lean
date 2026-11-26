import MuonOutlier.GridDyadic
import MuonOutlier.SpectralStabilityMatrix
import MuonOutlier.SpectralMatrixCorollaries

namespace MuonOutlier.GridSpectrum
open Set Filter MeasureTheory ProbabilityTheory Real SpectralSequence SpectralStability
open DyadicSpectrum MatrixBlockObjective SpectralMatrixLimit
open scoped Topology BigOperators ENNReal
noncomputable section

theorem matrix_scaled {J F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {n : ℕ} (hn : 0<n) (μ : Measure (Input (Fin n))) (r B : ℝ) (L : Layout J n) (P : Fin n→F) :
    matrixValue μ r B (scaled L) P=free μ r B L P := by
  have he : (fun i=>scaled L i/(n:ℝ))=L.level ∘ tag L := by
    funext i
    unfold scaled
    simp only [Function.comp_apply]
    field_simp [(Nat.cast_pos.mpr hn : (0:ℝ)<n).ne']
  simp only [matrixValue,free,he]

def widthSphere {F : ℕ→Type*} [∀ n,NormedAddCommGroup (F n)] [∀ n,InnerProductSpace ℝ (F n)]
    (A : ∀ n,Fin n→ℝ) (B : Budget) (P : ∀ n,Fin n→F n) (n : ℕ) :=
  matrixValue (ambientSphere n) 1 (B.slope n) (A n) (P n)

def widthGaussian {F : ℕ→Type*} [∀ n,NormedAddCommGroup (F n)] [∀ n,InnerProductSpace ℝ (F n)]
    (A : ∀ n,Fin n→ℝ) (B : Budget) (P : ∀ n,Fin n→F n) (n : ℕ) :=
  matrixValue (stdGaussian (Input (Fin n))) (1/sqrt n) (B.slope n) (A n) (P n)

theorem bound_near_limit {V W : ℕ→EReal} {d : ℕ→ℝ} {C r v : ℝ}
    (hlim : FiniteLimit W v) (hd : Tendsto d atTop (𝓝 r))
    (he : ∀ᶠ n in atTop, ∃ p q : ℝ, V n=p ∧ W n=q ∧ |p-q|≤C*d n) :
    (∀ᶠ n in atTop, V n≠⊥ ∧ V n≠⊤) ∧ ∀ ε>0, ∀ᶠ n in atTop, |(V n).toReal-v| ≤ C*r+ε := by
  refine ⟨he.mono (fun n hn=> ?_),?_⟩
  · obtain ⟨p,_,hp,_,_⟩ := hn
    rw [hp]
    exact ⟨EReal.coe_ne_bot _,EReal.coe_ne_top _⟩
  intro ε hε
  have H := (hd.const_mul C).add ((hlim.2.sub_const v).abs)
  simp only [sub_self,abs_zero,add_zero] at H
  filter_upwards [he,H.eventually_lt_const (lt_add_of_pos_right _ hε)] with n h h'
  obtain ⟨p,q,hp,hq,hpq⟩ := h
  rw [hp,EReal.toReal_coe]
  rw [hq,EReal.toReal_coe] at h'
  linarith [abs_sub_le p q v]

theorem fixed_level {F : ℕ→Type*} [∀ n,NormedAddCommGroup (F n)] [∀ n,InnerProductSpace ℝ (F n)]
    (A : ∀ n,Fin n→ℝ) (hA : ∀ n i, 0≤A n i) {a : ℝ→ℝ} (ha : MemLp a 2 unitLaw)
    (hp : ∀ᵐ t ∂unitLaw,0<a t) (hm : ∫ t,a t ∂unitLaw=1)
    (hlim : Tendsto (fun n=>size (step (A n)-a)) atTop (𝓝 0))
    (B : Budget) (P : ∀ n,Fin n→F n) (hP : ∀ n,Orthonormal ℝ (P n)) (l : ℕ) :
    let D := approximant a l ha hp hm
    let C := sqrt (2*π)
    let r := size (average a l-a)
    ((∀ᶠ n in atTop, widthSphere A B P n≠⊥ ∧ widthSphere A B P n≠⊤) ∧
      ∀ ε>0, ∀ᶠ n in atTop, |(widthSphere A B P n).toReal-angValue D.theta D.mass B.b|≤C*r+ε) ∧
    ((∀ᶠ n in atTop, widthGaussian A B P n≠⊥ ∧ widthGaussian A B P n≠⊤) ∧
      ∀ ε>0, ∀ᶠ n in atTop, |(widthGaussian A B P n).toReal-LargeBudget.free D.theta_pos D.mass_pos B.b|≤C*r+ε) := by
  let D := approximant a l ha hp hm
  let Y := fun n=>scaled (D.layout n)
  let d := fun n=>rms (fun i=>A n i-Y n i)
  have hy := approximant_limit a l ha hp hm
  have hb : MemLp (average a l) 2 unitLaw := ha.condExp (by norm_num)
  have hdist := size_sub_limit ha hb (fun n=>step_memLp (A n)) (fun n=>step_memLp (Y n)) hlim hy
  have hsym : size (a-average a l)=size (average a l-a) := by
    simp only [size,Pi.sub_apply,sub_sq_comm (a _) (average a l _)]
  rw [hsym] at hdist
  have hd := hdist.congr' (show ∀ᶠ n in atTop, size (step (A n)-step (Y n))=d n by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (step_dist hn _ _).symm)
  have hnorm := norm_limit ha hlim
  have hyNorm := norm_limit hb hy
  have cp : 0<sqrt (2/π) := by positivity
  have gate {g : ℕ→ℝ} {v : ℝ} (hg : Tendsto g atTop (𝓝 v)) :
      ∀ᶠ n in atTop, 2*g n ≤ B.slope n * sqrt (2/π) := by
    filter_upwards [hg.eventually_lt_const (lt_add_one _),
      B.growth.eventually_ge_atTop (2*(v+1)/sqrt (2/π))] with n hn hB
    have h := (div_le_iff₀ cp).mp hB
    linarith
  have hG := gate hnorm
  have hY := gate hyNorm
  have ss := (sphere_matrix_limit D B P hP).1
  have gg := ((matrix_large_budget_gap D P hP).1 B).1
  have both := (eventually_gt_atTop (0:ℕ)).and ((B.growth.eventually_gt_atTop (0:ℝ)).and (hG.and hY))
  have H : ∀ᶠ n in atTop,
      (∃ u v : ℝ, widthSphere A B P n=u ∧ free (ambientSphere n) 1 (B.slope n) (D.layout n) (P n)=v ∧ |u-v|≤sqrt (2*π)*d n) ∧
      (∃ u v : ℝ, widthGaussian A B P n=u ∧ free (stdGaussian (Input (Fin n))) (1/sqrt n) (B.slope n) (D.layout n) (P n)=v ∧ |u-v|≤sqrt (2*π)*d n) := by
    filter_upwards [both] with n h
    obtain ⟨hn,hpos,hAG,hYG⟩ := h
    cases n with
    | zero => omega
    | succ m =>
      have hypos (i) : 0≤Y (m+1) i := mul_nonneg (Nat.cast_nonneg _) ((D.layout _).level_nonneg _)
      have hh := finite_width_stability hpos (A _) (Y _) (hA _) hypos hAG hYG (P _) (hP _)
      simpa only [widthSphere,widthGaussian,Y,matrix_scaled hn] using hh
  exact ⟨bound_near_limit ss hd (H.mono fun _ h=>h.1),bound_near_limit gg hd (H.mono fun _ h=>h.2)⟩

end
end MuonOutlier.GridSpectrum
