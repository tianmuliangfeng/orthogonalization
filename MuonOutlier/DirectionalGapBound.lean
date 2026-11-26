import MuonOutlier.DirectionalFinal
import MuonOutlier.DirectionalArbitrary
import MuonOutlier.DirectionalBlockBound
import MuonOutlier.DirectionalBlockAsymptotic

/-! Perturbation of the free-minus-ray gap for bounded directional curvature,
including width-dependent strengths. -/
namespace MuonOutlier.DirectionalFinal
open Filter Real Set MeasureTheory ProbabilityTheory DirectionalPhysical DirectionalLaws
  DirectionalBlock MatrixBlockObjective SpectralSequence SpectralMatrixLimit BlockDual
open scoped Topology BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

private theorem constant_weight_limit (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n)
    (hP : ∀ n, Orthonormal ℝ (P n)) (law : Law) (ray : Bool)
    (u : ℕ → ℝ) (a : ℝ) (hu : ∀ n, 0 ≤ u n) (ht : Tendsto u atTop (𝓝 a)) :
    FiniteLimit (fun n => value (inputs law n) (B.slope n) (D.layout n) (P n) (fun _ => u n) ray)
      (limitValue D.mass (fun j => 2*a*D.theta j) (feasibleEnergies law D.theta B.b) (domain J ray)) :=
  matrix_limits D B P hP (fun n _ => u n) (fun _ => a) (fun _ => ht)
    (Eventually.of_forall fun n _ => hu n) law ray

omit [Nonempty J] [DecidableEq J] in
private theorem typical_energy (D : Data J) (B : Budget) (law : Law) :
    D.theta ∈ feasibleEnergies law D.theta B.b := by
  have ha : D.theta ∈ angularSet D.theta B.b :=
    ⟨D.theta_pos,sum_theta D,
      ((angularRate_zero_iff D.theta_pos D.theta_pos (sum_theta D) (sum_theta D)).2.mpr rfl).trans_le B.nonneg⟩
  have hg : D.theta ∈ gaussianSet D.theta B.b :=
    ⟨D.theta_pos,by simpa [gaussianRate,fun i => (D.theta_pos i).ne'] using B.nonneg⟩
  cases law <;> first | exact ha | exact hg

private theorem transfer_brackets {V L R : Bool → ℕ → EReal} {l r : Bool → ℝ} {ε : ℝ}
    (br : ∀ᶠ n in atTop, ∀ ray, L ray n ≤ V ray n ∧ V ray n ≤ R ray n)
    (hL : ∀ ray, FiniteLimit (L ray) (l ray)) (hR : ∀ ray, FiniteLimit (R ray) (r ray))
    (hr : ∀ ray, r ray-l ray ≤ ε/2) (hz : ε = 0 → ∀ ray, l ray = r ray) :
    let G := freeRayGap (fun ray n => (V ray n).toReal)
    let G₀ := freeRayGap (fun ray n => (R ray n).toReal)
    (∀ᶠ n in atTop, ∀ ray, V ray n ≠ ⊥ ∧ V ray n ≠ ⊤) ∧
    limsup (fun n => |G n-G₀ n|) atTop ≤ ε/2 ∧
    (ε=0 → Tendsto (fun n => G n-G₀ n) atTop (𝓝 0)) ∧
    (∀ δ : ℝ, Tendsto G₀ atTop (𝓝 δ) → ε/2 < δ → ∃ c>0, ∀ᶠ n in atTop, c ≤ G n) := by
  have both := br.and ((eventually_all.mpr fun ray => (hL ray).1).and
    (eventually_all.mpr fun ray => (hR ray).1))
  have fin : ∀ᶠ n in atTop, ∀ ray, V ray n ≠ ⊥ ∧ V ray n ≠ ⊤ := by
    filter_upwards [both] with n h ray
    exact ⟨ne_bot_of_le_ne_bot (h.2.1 ray).1 (h.1 ray).1,ne_top_of_le_ne_top (h.2.2 ray).2 (h.1 ray).2⟩
  have bounds : ∀ᶠ n in atTop, ∀ ray, (L ray n).toReal ≤ (V ray n).toReal ∧
      (V ray n).toReal ≤ (R ray n).toReal := by
    filter_upwards [both,fin] with n h hn ray
    exact ⟨EReal.toReal_le_toReal (h.1 ray).1 (h.2.1 ray).1 (hn ray).2,
      EReal.toReal_le_toReal (h.1 ray).2 (hn ray).1 (h.2.2 ray).2⟩
  let re (A : Bool → ℕ → EReal) := fun ray n => (A ray n).toReal
  change (∀ᶠ n in atTop, ∀ ray, V ray n ≠ ⊥ ∧ V ray n ≠ ⊤) ∧
    limsup (fun n => |freeRayGap (re V) n - freeRayGap (re R) n|) atTop ≤ ε/2 ∧ _
  refine ⟨fin,bracket_limsup (L:=re L) (R:=re R) (M:=re V) (l:=l) (r:=r) bounds
    (fun ray => (hL ray).2) (fun ray => (hR ray).2) hr,?_,?_⟩
  · intro h0
    exact bracket_vanishing (L:=re L) (R:=re R) (M:=re V) (v:=r) bounds
      (fun ray => hz h0 ray ▸ (hL ray).2) (fun ray => (hR ray).2)
  · intro δ hδ hpos
    have hv : r false-r true=δ := tendsto_nhds_unique ((hR false).2.sub (hR true).2) hδ
    exact bracket_separated (L:=re L) (R:=re R) (M:=re V) (l:=l) (r:=r) (ε:=ε)
      bounds (hL false).2 (hR true).2 (hr false) (hv ▸ hpos)

theorem perturbation_bound (D : Data J) (B : Budget) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n))
    (law : Law) (M : ∀ n, Input (Fin n) → F n →L[ℝ] F n)
    (hm : ∀ n (Q : Fin n → F n), AEStronglyMeasurable
      (fun x => inner ℝ (act Q x) (M n x (act Q x))) (inputs law n))
    (hM : ∀ n x y, 0 ≤ inner ℝ y (M n x y) ∧ inner ℝ y (M n x y) ≤ ‖y‖^2)
    {e : ℕ → ℝ} {ε : ℝ} (he : ∀ n, 0 ≤ e n) (ht : Tendsto e atTop (𝓝 ε)) :
    let V := fun ray n => DirectionalArbitrary.best (inputs law n) (B.slope n) (D.layout n) (P n) (M n) (e n) ray
    let G := freeRayGap (fun ray n => (V ray n).toReal)
    let G₀ := gap D B P (fun _ => 0) law
    (∀ᶠ n in atTop, ∀ ray, V ray n ≠ ⊥ ∧ V ray n ≠ ⊤) ∧
    limsup (fun n => |G n-G₀ n|) atTop ≤ ε/2 ∧
    (ε=0 → Tendsto (fun n => G n-G₀ n) atTop (𝓝 0)) ∧
    (∀ δ : ℝ, Tendsto G₀ atTop (𝓝 δ) → ε/2 < δ → ∃ c>0, ∀ᶠ n in atTop, c ≤ G n) := by
  let V : Bool → ℕ → EReal := fun ray n => DirectionalArbitrary.best (inputs law n) (B.slope n) (D.layout n) (P n) (M n) (e n) ray
  let R : Bool → ℕ → EReal := fun ray n => value (inputs law n) (B.slope n) (D.layout n) (P n) (fun _ => 0) ray
  let L : Bool → ℕ → EReal := fun ray n => value (inputs law n) (B.slope n) (D.layout n) (P n) (fun _ => e n/2) ray
  let K := feasibleEnergies law D.theta B.b
  let r := fun ray => limitValue D.mass (fun _ => 0) K (domain J ray)
  let l := fun ray => limitValue D.mass (fun j => ε*D.theta j) K (domain J ray)
  have hR (ray : Bool) : FiniteLimit (R ray) (r ray) := by
    have h := constant_weight_limit D B P hP law ray (fun _ => 0) 0
      (fun _ => le_rfl) tendsto_const_nhds
    simp only [mul_zero,zero_mul] at h
    exact h
  have hL (ray : Bool) : FiniteLimit (L ray) (l ray) := by
    have h := constant_weight_limit D B P hP law ray (fun n=>e n/2) (ε/2)
      (fun n => div_nonneg (he n) (by norm_num)) (ht.div_const 2)
    rw [show 2*(ε/2) = ε by ring] at h
    exact h
  have br : ∀ᶠ n in atTop, ∀ ray, L ray n ≤ V ray n ∧ V ray n ≤ R ray n := by
    filter_upwards [eventually_gt_atTop (0:ℕ),B.growth.eventually_ge_atTop 0] with n hn hb ray
    let _ : NeZero n := ⟨hn.ne'⟩
    obtain ⟨hprob,hi,hcov⟩ := properties law (n:=n)
    let _ : IsProbabilityMeasure (inputs law n) := hprob
    exact DirectionalArbitrary.bracket (μ:=inputs law n) hi hcov (D.layout n) (P n) (hP n)
      (M n) (hm n) (hM n) hb (he n) ray
  have hε : 0 ≤ ε := le_of_tendsto_of_tendsto' tendsto_const_nhds ht he
  have hr (ray : Bool) : r ray-l ray ≤ ε/2 :=
    (value_reduction (K:=K) (D:=domain J ray) (θ:=D.theta) (k:=fun j=>ε*D.theta j) (ε:=ε)
      (domain_scales ray) D.theta_pos (typical_energy D B law) hε
      (fun i => mul_nonneg hε (D.theta_pos i).le) (fun _ => le_rfl) D.mass).2
  have hz (he0 : ε=0) (ray : Bool) : l ray = r ray := by
    unfold l r
    simp only [he0,zero_mul]
  exact transfer_brackets (L:=L) (V:=V) (R:=R) (l:=l) (r:=r) (ε:=ε) br hL hR hr hz

end
end MuonOutlier.DirectionalFinal
