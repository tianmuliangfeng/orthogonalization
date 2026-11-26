import MuonOutlier.ModerateLower
import MuonOutlier.SpectralMatrixScores

/-! The free and polar matrix gains attain the lower bounds of E.3. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real MatchedMatrix GaussianDirection MatrixBlockObjective
open SpectralSequence SpectralMatrixLimit BlockDual
open scoped BigOperators
noncomputable section
variable {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype J]

def coefficient {n : ℕ} (L : Layout J n) := sqrt (dualSq (share L) (fraction L))
def trialScale {n : ℕ} (L : Layout J n) (j : J) := share L j/(fraction L j * coefficient L)
def peak {n : ℕ} [Nonempty J] (L : Layout J n) := Finset.univ.sup' Finset.univ_nonempty (trialScale L)

/-- Deterministic current-width parameters and the exact squared norm
normalization of the trial singular scales. -/
theorem trial_parameters {m : ℕ} [Nonempty J] (L : Layout J (m+1))
    (hk : ∀ j, 0 < L.size j) (hs : ∑ j, share L j = 1) :
    0 < coefficient L ∧ 0 < peak L ∧
    (∀ i, |trialScale L (tag L i)| ≤ peak L) ∧
    (∑ i, (trialScale L (tag L i))^2 = (m+1:ℕ)) ∧
    (∑ i, (L.level ∘ tag L) i * trialScale L (tag L i) = coefficient L) := by
  classical
  let n := ((m+1:ℕ):ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hθ (j) : 0 < fraction L j := div_pos (Nat.cast_pos.mpr (hk j)) hn
  have hfloor := (simplex_dual_floor hθ hs (sum_fraction L (Nat.succ_ne_zero _))).1
  have hC : 0 < coefficient L := sqrt_pos.mpr (zero_lt_one.trans_le hfloor)
  have hC2 : (coefficient L)^2 = dualSq (share L) (fraction L) := Real.sq_sqrt (zero_le_one.trans hfloor)
  have hx (j) : 0 ≤ trialScale L j := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (L.level_nonneg j)) (mul_pos (hθ j) hC).le
  have hmax (j) : trialScale L j ≤ peak L := Finset.le_sup' _ (Finset.mem_univ j)
  have hlin : ∑ j, share L j*trialScale L j = coefficient L := by
    calc
      _ = dualSq (share L) (fraction L) / coefficient L := by
        unfold trialScale dualSq
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [← hC2]; field_simp
  have hen : ∑ j, fraction L j*(trialScale L j)^2 = 1 := by
    calc
      _ = dualSq (share L) (fraction L) / (coefficient L)^2 := by
        unfold trialScale dualSq
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by field_simp [(hθ j).ne', hC.ne'])
      _ = _ := by rw [hC2,div_self (zero_lt_one.trans_le hfloor).ne']
  have hM : 0 < peak L := by
    by_contra! h
    have hh (j) : trialScale L j = 0 := le_antisymm ((hmax j).trans h) (hx j)
    simp [hh] at hen
  have hcount (f : J → ℝ) : ∑ i, f (tag L i) = ∑ j, (L.size j : ℝ)*f j := by
    rw [← L.index.sum_comp (fun i => f (tag L i)),Fintype.sum_sigma]
    simp [tag,nsmul_eq_mul]
  have he : ∑ i, (trialScale L (tag L i))^2 = (m+1:ℕ) := by
    rw [hcount (fun j => (trialScale L j)^2)]
    calc
      _ = n*∑ j, fraction L j*(trialScale L j)^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by change _ = n*((L.size j/n)*_); field_simp [hn.ne'])
      _ = _ := by rw [hen,mul_one]
  have hg := hcount (fun j => L.level j*trialScale L j)
  simp only [Function.comp_apply]
  refine ⟨hC,hM,fun i => by rw [abs_of_nonneg (hx _)]; exact hmax _,he,?_⟩
  rw [hg, ← hlin]
  exact Finset.sum_congr rfl (fun j _ => by unfold share; ring)

theorem free_lower {m : ℕ} [Nonempty J] (L : Layout J (m+1))
    (hk : ∀ j, 0 < L.size j) (hs : ∑ j, share L j = 1)
    (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) {B : ℝ} (hB : 1 < B) :
    let n := ((m+1:ℕ):ℝ); let M := peak L; let C := coefficient L
    let d := M*sqrt (2*log B/n); let err := M*sqrt (π/(2*n)); let μ := meanRadius (m+1)
    (((C-err)/(1+d) : ℝ) : EReal) ≤ free (stdGaussian (Space m)) (1/sqrt n) B L P ∧
      (((μ*C-err)/(1+d) : ℝ) : EReal) ≤ free (ambientSphere (m+1)) 1 B L P := by
  obtain ⟨_,hm,hcap,hsum,hlin⟩ := trial_parameters L hk hs
  have H := trial_matrix_pair (L.level ∘ tag L) (fun i => trialScale L (tag L i)) P hP hm hB hcap hsum
  dsimp only at H ⊢
  rw [hlin] at H
  constructor
  · exact (EReal.coe_le_coe_iff.mpr H.1).trans (le_iSup (fun Q => ((-rectLoss (stdGaussian (Space m)) (1/sqrt (m+1:ℕ)) B (L.level ∘ tag L) P Q : ℝ):EReal)) _)
  · exact (EReal.coe_le_coe_iff.mpr H.2).trans (le_iSup (fun Q => ((-rectLoss (ambientSphere (m+1)) 1 B (L.level ∘ tag L) P Q : ℝ):EReal)) _)

/-- Exact current-width lower estimates on the common-scale polar ray.
Only total gradient mass enters this trial. -/
theorem polar_lower {m : ℕ} (L : Layout J (m+1)) (hs : ∑ j, share L j = 1)
    (P : Fin (m+1) → F) (hP : Orthonormal ℝ P) {B : ℝ} (hB : 1 < B) :
    let n := ((m+1:ℕ):ℝ)
    let d := sqrt (2*log B/n); let err := sqrt (π/(2*n)); let μ := meanRadius (m+1)
    (((1-err)/(1+d) : ℝ) : EReal) ≤ polar (stdGaussian (Space m)) (1/sqrt n) B L P ∧
      (((μ-err)/(1+d) : ℝ) : EReal) ≤ polar (ambientSphere (m+1)) 1 B L P := by
  let n := ((m+1:ℕ):ℝ)
  let d := sqrt (2*log B/n)
  let μ := meanRadius (m+1)
  have hn : 0 < 1+d := by unfold d; positivity
  have hp : 0 ≤ μ := integral_nonneg (fun _ => div_nonneg (norm_nonneg _) (sqrt_nonneg _))
  let tG : Set.Ici (0:ℝ) := ⟨1/(1+d),div_nonneg zero_le_one hn.le⟩
  let tS : Set.Ici (0:ℝ) := ⟨μ/(1+d),div_nonneg hp hn.le⟩
  have hsum : ∑ i, (L.level ∘ tag L) i = 1 := by
    rw [← L.index.sum_comp (fun i => (L.level ∘ tag L) i),Fintype.sum_sigma]
    simpa [tag,nsmul_eq_mul,share] using hs
  have h := trial_matrix_pair (L.level ∘ tag L) (fun _ => 1) P hP (M:=1) (by norm_num) hB
    (fun _ => by norm_num) (by simp)
  simp only [mul_one,one_mul,hsum] at h
  constructor
  · exact (EReal.coe_le_coe_iff.mpr h.1).trans (le_iSup (fun u : Set.Ici (0:ℝ) => ((-rectLoss (stdGaussian (Space m)) (1/sqrt n) B (L.level ∘ tag L) P (fun i => u.val • P i) : ℝ):EReal)) tG)
  · exact (EReal.coe_le_coe_iff.mpr h.2).trans (le_iSup (fun u : Set.Ici (0:ℝ) => ((-rectLoss (ambientSphere (m+1)) 1 B (L.level ∘ tag L) P (fun i => u.val • P i) : ℝ):EReal)) tS)

end
end MuonOutlier.Moderate
