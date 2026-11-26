import MuonOutlier.SpechtMax
import MuonOutlier.SpechtExponent
import MuonOutlier.UniformSharpExamples
import MuonOutlier.BetaProposition
import MuonOutlier.Consequences

/-! Dimension-dependent cost and determinant on every two-level vertex. -/
namespace MuonOutlier.Specht
open Set MeasureTheory Moments SphereGain SphereRotation Matrix Real BetaMatrix
open scoped BigOperators ENNReal NNReal
noncomputable section

variable {n : ℕ}

def vertex (κ : ℝ) (A : Finset (Fin n)) : corners (ι:=Fin n) κ :=
  ⟨fun i=>if i∈A then κ else 1,fun i _=>by by_cases hi : i∈A <;> simp [hi]⟩

def highs {κ : ℝ} (w : corners (ι:=Fin n) κ) := Finset.univ.filter (fun i=>w.val i=κ)

theorem vertex_highs {κ : ℝ} (w : corners (ι:=Fin n) κ) : vertex κ (highs w)=w := by
  ext i
  change (if i∈highs w then κ else 1)=w.val i
  by_cases hi : w.val i=κ
  · simp [highs,hi]
  · have h := w.property i (Set.mem_univ i)
    rcases Set.mem_insert_iff.mp h with h | h
    · simp [highs,hi,h.symm]
    · exact (hi (Set.mem_singleton_iff.mp h)).elim

def fraction (A : Finset (Fin n)) := (A.card:ℝ)/n

theorem vertex_mass [NeZero n] (κ:ℝ) (A : Finset (Fin n)) :
    mass (vertex κ A).val=n*mean κ (fraction A) := by
  rw [mass,vertex,UniformSlab.split_sum]
  unfold mean fraction
  field_simp [show (n:ℝ)≠0 by exact_mod_cast NeZero.ne n]
  ring

theorem vertex_normalized [NeZero n] {κ:ℝ} (hk : 1≤κ) (A : Finset (Fin n)) (i : Fin n) :
    (n:ℝ)*normalized (vertex κ A).val i=(if i∈A then κ else 1)/mean κ (fraction A) := by
  have hθ : 0≤fraction A := by unfold fraction; positivity
  have hd : 0<mean κ (fraction A) := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk) hθ)
  simp only [normalized,vertex_mass]
  change (n:ℝ)*((if i∈A then κ else 1)/(n*mean κ (fraction A)))=_
  field_simp [hd.ne',show (n:ℝ)≠0 by exact_mod_cast NeZero.ne n]

theorem vertex_logdet [NeZero n] {κ:ℝ} (hk : 1≤κ) (A : Finset (Fin n)) :
    log (((n:ℝ) • diagonal (normalized (vertex κ A).val)).det) = -(n*exponent κ (fraction A)) := by
  let d := mean κ (fraction A)
  have hθ : 0≤fraction A := by unfold fraction; positivity
  have hd : 0<d := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hk) hθ)
  have hk0 := zero_lt_one.trans_le hk
  have he : (n:ℝ) • diagonal (normalized (vertex κ A).val)=diagonal (fun i=> (if i∈A then κ else 1)/d) := by
    ext i j
    by_cases h : i=j
    · subst j; simpa [d] using vertex_normalized hk A i
    · simp [h]
  rw [he,det_diagonal,Real.log_prod]
  · have H (i : Fin n) : log ((if i∈A then κ else 1)/d) = if i∈A then log κ-log d else -log d := by
      split_ifs <;> simp [log_div,hk0.ne',hd.ne']
    simp only [H,UniformSlab.split_sum,exponent]
    change _ = -((n:ℝ)*(log d-(A.card/n)*log κ))
    field_simp [show (n:ℝ)≠0 by exact_mod_cast NeZero.ne n]
    ring
  · intro i _
    split_ifs <;> positivity

theorem vertex_log_bounds {m : ℕ} (hm : 1≤m) {κ:ℝ} (hk : 1≤κ) (A : Finset (Fin (m+1))) :
    let N := ((m+1:ℕ):ℝ)
    let E := N*exponent κ (fraction A)/2
    let K := cornerCap κ (vertex κ A)
    K≠⊤ ∧ 0<K.toReal ∧ E≤log K.toReal ∧ log K.toReal≤E+log (500*N) := by
  let C := diagonal (normalized (vertex κ A).val)
  let N := ((m+1:ℕ):ℝ)
  let K := cornerCap κ (vertex κ A)
  obtain ⟨hC,ht,_⟩ := corner_admissible hk (vertex κ A)
  have hdet : 0<(N • C).det := (hC.smul (by dsimp only [N]; positivity : 0<N)).det_pos
  have hs := sqrt_pos.mpr hdet
  have hu := UniformSlab.uniform_cap hm C hC ht
  change 1≤K*ENNReal.ofReal (sqrt (N • C).det) ∧ _ at hu
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.2
  have hlo := ENNReal.toReal_mono hfin hu.1
  have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu.2
  change ENNReal.toReal 1 ≤ (K*ENNReal.ofReal (sqrt (N • C).det)).toReal at hlo
  rw [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le] at hlo
  have hK := (pos_of_mul_pos_left (zero_lt_one.trans_le hlo) hs.le)
  have htop := ENNReal.toReal_pos_iff.mp hK
  have hmin := UniformSlab.upper_ge_sixty (N:=N) (M:=UniformSlab.operatorNorm (N • C))
    (by dsimp only [N]; norm_cast; omega) (UniformSlab.op_one_of_trace _ (by simp [C,N,ht,Matrix.trace_smul]))
  have HH : 0≤min (500*N) (800*sqrt (N*UniformSlab.operatorNorm (N • C))) := le_trans (by norm_num : (0:ℝ)≤60) hmin
  change (K*ENNReal.ofReal (sqrt (N • C).det)).toReal≤(ENNReal.ofReal _).toReal at hhi
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le,ENNReal.toReal_ofReal HH] at hhi
  have hb := Consequences.threshold_log_bounds hK hdet hlo (hhi.trans (min_le_left ..))
  rw [show log (N • C).det = -(N*exponent κ (fraction A)) from vertex_logdet hk A] at hb
  exact ⟨htop.2.ne,hK,by simpa only [neg_div,neg_neg] using hb.1,by simpa only [neg_div,neg_neg] using hb.2⟩

end
end MuonOutlier.Specht
