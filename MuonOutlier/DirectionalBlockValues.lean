import MuonOutlier.DirectionalBlockLimit
import MuonOutlier.SpectralSequence

/-! Values of the two scale classes and the resulting zero-gap tests. -/
namespace MuonOutlier.DirectionalBlock
open Set Filter Real BlockDual SpectralSequence GaussianOptimum
open scoped Topology BigOperators
noncomputable section
variable {J : Type*} [Fintype J]

def ScaleClass (D : Set (J → ℝ)) : Prop :=
  IsClosed D ∧ (fun _ => 0) ∈ D ∧ ∀ y ∈ D, ∀ a ∈ Ioo (0:ℝ) 1, (fun i => a*y i) ∈ D

omit [Fintype J] in
theorem scaleClass_univ : ScaleClass (univ : Set (J → ℝ)) :=
  ⟨isClosed_univ, mem_univ _, fun _ _ _ _ => mem_univ _⟩

omit [Fintype J] in
theorem scaleClass_common : ScaleClass (common : Set (J → ℝ)) :=
  ⟨common_closed, fun _ _ => rfl, fun _ h _ _ i j => congrArg (_ * ·) (h i j)⟩

def limitValue (s k : J → ℝ) (K D : Set (J → ℝ)) : ℝ :=
  sSup (objective s k '' (D ∩ {y | Feasible K y}))

theorem attained {K D : Set (J → ℝ)} {θ : J → ℝ} (hD : ScaleClass D)
    (hθ : ∀ i, 0 < θ i) (ht : θ ∈ K) (s k : J → ℝ) :
    IsGreatest (objective s k '' (D ∩ {y | Feasible K y})) (limitValue s k K D) := by
  obtain ⟨v,hv⟩ := maximum_exists hD.1 hD.2.1 hθ ht s k
  simpa only [limitValue,hv.csSup_eq] using hv

theorem sphere_value [Nonempty J] (S : Data J) (B : Budget)
    {kN : ℕ → J → ℝ} {k : J → ℝ} (hk : ∀ i, Tendsto (fun n => kN n i) atTop (𝓝 (k i)))
    (hn : ∀ᶠ n in atTop, ∀ i, 0 ≤ kN n i) {D : Set (J → ℝ)} (hD : ScaleClass D) :
    Tendsto (blockValue (AngularOptimum.score 1 (fun n => fraction (S.layout n))
      (fun n => share (S.layout n)) B.slope) kN D) atTop
      (𝓝 (limitValue S.mass k (angularSet S.theta B.b) D)) := by
  apply angular_block_limit (sphere S B) hk hn hD.1 hD.2.1 hD.2.2
  apply attained hD S.theta_pos
  exact ⟨S.theta_pos,sum_theta S, ((angularRate_zero_iff S.theta_pos S.theta_pos (sum_theta S) (sum_theta S)).2.mpr rfl).trans_le B.nonneg⟩

theorem gaussian_value [Nonempty J] (S : Data J) (B : Budget)
    {kN : ℕ → J → ℝ} {k : J → ℝ} (hk : ∀ i, Tendsto (fun n => kN n i) atTop (𝓝 (k i)))
    (hn : ∀ᶠ n in atTop, ∀ i, 0 ≤ kN n i) {D : Set (J → ℝ)} (hD : ScaleClass D) :
    Tendsto (blockValue (GaussianOptimum.score 1 (fun n => fraction (S.layout n))
      (fun n => share (S.layout n)) B.slope) kN D) atTop
      (𝓝 (limitValue S.mass k (gaussianSet S.theta B.b) D)) := by
  apply gaussian_block_limit (gauss S B) hk hn hD.1 hD.2.1 hD.2.2
  apply attained hD S.theta_pos
  change S.theta ∈ gaussianSet S.theta B.b
  refine ⟨S.theta_pos, ?_⟩
  simpa [gaussianRate, fun j => (S.theta_pos j).ne'] using B.nonneg

theorem common_objective (s k : J → ℝ) (t : ℝ) (hs : ∑ i, s i = 1) :
    objective s k (fun _ => t) = t - (∑ i, k i)*t^2/2 := by
  simp only [objective, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, hs, one_mul]

theorem endpoint_value [Nonempty J] {s k : J → ℝ} {K : Set (J → ℝ)} {t : ℝ}
    (hs : ∑ i, s i = 1) (hk : ∀ i, 0 ≤ k i) (hc : 0 < massScale k t)
    (hmax : IsGreatest {r : ℝ | Feasible K (fun _ => r)} t) :
    limitValue s k K common = objective s k (fun _ => t) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_,⟨fun _ _ => rfl, hmax.1⟩, rfl⟩,?_⟩
  rintro _ ⟨y,⟨hcom,hf⟩,rfl⟩
  let j : J := Classical.choice inferInstance
  have he : y = fun _ => y j := funext fun i => hcom i j
  have hfeas : Feasible K (fun _ => y j) := he ▸ hf
  have hle := hmax.2 hfeas
  change y j ≤ t at hle
  conv_lhs => rw [he]
  rw [common_objective _ _ _ hs, common_objective _ _ _ hs]
  have hs0 : 0 ≤ ∑ i, k i := Finset.sum_nonneg fun i _ => hk i
  unfold massScale at hc
  nlinarith only [mul_nonneg (sub_nonneg.mpr hle) hc.le,
    mul_nonneg (sq_nonneg (t-y j)) hs0]

theorem gap_zero_iff [Nonempty J] {s k θ : J → ℝ} {K : Set (J → ℝ)} {t : ℝ}
    (hθ : ∀ i, 0 < θ i) (htyp : θ ∈ K) (hs : ∑ i, s i = 1) (hk : ∀ i, 0 ≤ k i)
    (hc : 0 < massScale k t) (hmax : IsGreatest {r : ℝ | Feasible K (fun _ => r)} t) :
    limitValue s k K univ - limitValue s k K common = 0 ↔
      ∀ y, Feasible K y → objective s k y ≤ objective s k (fun _ => t) := by
  rw [sub_eq_zero,endpoint_value hs hk hc hmax]
  have hv := attained scaleClass_univ hθ htyp s k
  constructor
  · intro he y hy
    exact (hv.2 ⟨y,⟨mem_univ _,hy⟩,rfl⟩).trans_eq he
  · intro h
    obtain ⟨y,⟨_,hy⟩,hyv⟩ := hv.1
    exact le_antisymm (hyv ▸ h y hy) (hv.2 ⟨_,⟨mem_univ _,hmax.1⟩,rfl⟩)

theorem angular_gap_iff [Nonempty J] {s k θ : J → ℝ} {b : ℝ}
    (hs : ∑ i, s i = 1) (hθ : ∀ i, 0 < θ i) (ht : ∑ i, θ i = 1)
    (hb : 0 ≤ b) (hk : ∀ i, 0 ≤ k i) (hsmall : ∀ i, k i < s i) :
    let K := angularSet θ b
    limitValue s k K univ - limitValue s k K common = 0 ↔ angularRate θ (shifted s k 1) ≤ b := by
  dsimp only
  have hc := (shift_normalized (t:=1) hs (by simpa using hsmall)).1
  have htyp : θ ∈ angularSet θ b :=
    ⟨hθ,ht, ((angularRate_zero_iff hθ hθ ht ht).2.mpr rfl).trans_le hb⟩
  have hmax : IsGreatest {r : ℝ | Feasible (angularSet θ b) (fun _ => r)} 1 := by
    refine ⟨⟨fun _ => zero_le_one,fun _ hu => by simpa [energy] using hu.2.1.le⟩,?_⟩
    intro t h
    have ht2 := h.2 θ htyp
    simp only [energy, ← Finset.sum_mul, ht, one_mul] at ht2
    nlinarith [sq_nonneg (t-1)]
  rw [gap_zero_iff hθ htyp hs hk hc hmax]
  exact angular_criterion hs hθ ht hb hk hsmall

theorem gaussian_gap_iff [Nonempty J] {s k θ : J → ℝ} {H : ℝ}
    (hs : ∑ i, s i = 1) (hθ : ∀ i, 0 < θ i) (ht : ∑ i, θ i = 1)
    (hH : 1 ≤ H) (hk : ∀ i, 0 ≤ k i) (hsmall : ∀ i, k i < s i) :
    let K := gaussianSet θ (radialRate H)
    limitValue s k K univ - limitValue s k K common = 0 ↔ shifted s k (sqrt (1/H)) = θ := by
  dsimp only
  have ht1 : sqrt (1/H) ≤ 1 := sqrt_le_one.mpr ((div_le_one (zero_lt_one.trans_le hH)).mpr hH)
  have hc := (shift_normalized hs (fun i => (mul_le_of_le_one_left (hk i) ht1).trans_lt (hsmall i))).1
  have hb : 0 ≤ radialRate H := by
    unfold radialRate
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hH)]
  have htyp : θ ∈ gaussianSet θ (radialRate H) := ⟨hθ,by simpa [gaussianRate,fun i => (hθ i).ne'] using hb⟩
  rw [gap_zero_iff hθ htyp hs hk hc (gaussian_common_optimum hθ ht hH)]
  exact gaussian_criterion hs hθ ht hH hk hsmall

end
end MuonOutlier.DirectionalBlock
