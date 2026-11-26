import MuonOutlier.SpectralStability

/-! Stability of the supremum, including unbounded trial sets. -/
namespace MuonOutlier.SpectralStability
open MeasureTheory ProbabilityTheory Real MatrixBlockObjective BlockSymmetry GaussianDirection
open scoped BigOperators
noncomputable section

variable {n : ℕ}
abbrev Trial (n : ℕ) := {x : Fin n → ℝ // ∀ i, 0 ≤ x i}

def score (a : Fin n → ℝ) (B : ℝ) (H : (Fin n → ℝ) → ℝ) (x : Trial n) :=
  pairing a x.val - B * H x.val

def value (a : Fin n → ℝ) (B : ℝ) (H : (Fin n → ℝ) → ℝ) : EReal :=
  ⨆ x : Trial n, ((score a B H x : ℝ) : EReal)

theorem trial_bound (hn : 0<n) {a : Fin n → ℝ} {B c : ℝ} {H : (Fin n → ℝ) → ℝ}
    (hc : 0<c) (hB : 0<B) (hgate : 2*rms a ≤ B*c) (x : Trial n)
    (hmean : rms x.val*c ≤ H x.val+1) (hgood : 0 ≤ score a B H x) :
    rms x.val ≤ 2/c := by
  have h := pairing_le hn a x.val
  unfold score at hgood
  have h1 := mul_le_mul_of_nonneg_left hmean hB.le
  have h2 := mul_le_mul_of_nonneg_right hgate (sqrt_nonneg ((∑ i, x.val i^2) / n))
  change 2*rms a * rms x.val ≤ B*c*rms x.val at h2
  apply (le_div_iff₀ hc).mpr
  by_contra! h'
  nlinarith [mul_lt_mul_of_pos_left h' hB]

theorem value_finite (hn : 0<n) {a : Fin n → ℝ} {B c : ℝ} {H : (Fin n → ℝ) → ℝ}
    (hc : 0<c) (hB : 0<B) (hgate : 2*rms a ≤ B*c) (hH : ∀ x, 0≤H x)
    (hzero : H (fun _ => 0) = 0) (hmean : ∀ x, rms x*c≤H x+1) :
    ∃ v : ℝ, value a B H=v ∧ 0≤v := by
  let z : Trial n := ⟨fun _ => 0, fun _ => le_rfl⟩
  have hz : score a B H z=0 := by simp [score,pairing,z,hzero]
  have hl := le_iSup (fun x : Trial n => ((score a B H x:ℝ):EReal)) z
  rw [hz] at hl
  have hu : value a B H ≤ ((rms a*(2/c):ℝ):EReal) := by
    apply iSup_le
    intro x
    apply EReal.coe_le_coe_iff.mpr
    by_cases hp : 0≤score a B H x
    · have hr := trial_bound hn hc hB hgate x (hmean _) hp
      have hp' := (pairing_le hn a x.val).trans (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _))
      exact (sub_le_self _ (mul_nonneg hB.le (hH _))).trans hp'
    · exact (le_of_not_ge hp).trans (mul_nonneg (sqrt_nonneg _) (by positivity))
  have ht : value a B H ≠ ⊤ := (hu.trans_lt (EReal.coe_lt_top _)).ne
  have hb : value a B H ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le hl).ne'
  have he := EReal.coe_toReal ht hb
  refine ⟨_,he.symm,?_⟩
  exact EReal.coe_le_coe_iff.mp (hl.trans_eq he.symm)

theorem variation (hn : 0<n) {a b : Fin n → ℝ} {B c : ℝ} {H : (Fin n → ℝ) → ℝ}
    (hc : 0<c) (hB : 0<B) (ha : 2*rms a ≤ B*c) (hb : 2*rms b ≤ B*c)
    (hH : ∀ x, 0≤H x) (hzero : H (fun _ => 0)=0) (hmean : ∀ x, rms x*c≤H x+1) :
    ∃ u v : ℝ, value a B H=u ∧ value b B H=v ∧
      |u-v| ≤ (2/c)*rms (fun i => a i-b i) := by
  obtain ⟨u,hu,hu0⟩ := value_finite hn hc hB ha hH hzero hmean
  obtain ⟨v,hv,hv0⟩ := value_finite hn hc hB hb hH hzero hmean
  have oneWay (p q : Fin n → ℝ) (w : ℝ) (hw : value q B H=w) (hw0 : 0≤w)
      (hgate : 2*rms p ≤ B*c) :
      value p B H ≤ ((w+(2/c)*rms (fun i => p i-q i) : ℝ):EReal) := by
    apply iSup_le
    intro x
    apply EReal.coe_le_coe_iff.mpr
    by_cases hp : 0≤score p B H x
    · have hr := trial_bound hn hc hB hgate x (hmean _) hp
      have hq := le_iSup (fun t : Trial n => ((score q B H t:ℝ):EReal)) x
      change ((score q B H x:ℝ):EReal) ≤ value q B H at hq
      rw [hw] at hq
      have hlin : pairing p x.val-pairing q x.val=pairing (fun i => p i-q i) x.val := by
        simp only [pairing,sub_mul,Finset.sum_sub_distrib,sub_div]
      have he : score p B H x-score q B H x=pairing (fun i => p i-q i) x.val := by
        unfold score
        linarith
      have hdiff := (pairing_le hn (fun i => p i-q i) x.val).trans
        (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _))
      linarith [EReal.coe_le_coe_iff.mp hq]
    · have hp0 : 0 ≤ (2/c)*rms (fun i => p i-q i) := mul_nonneg (by positivity) (sqrt_nonneg _)
      linarith
  have h := oneWay a b v hv hv0 ha
  have h' := oneWay b a u hu hu0 hb
  have swap : rms (fun i => b i-a i)=rms (fun i => a i-b i) := by
    simp only [rms,sub_sq_comm (b _) (a _)]
  rw [hu] at h
  rw [hv,swap] at h'
  refine ⟨u,v,hu,hv, abs_le.mpr ?_⟩
  constructor <;> linarith [EReal.coe_le_coe_iff.mp h,EReal.coe_le_coe_iff.mp h']

end
end MuonOutlier.SpectralStability
