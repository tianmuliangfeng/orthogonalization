import MuonOutlier.SpectralMatrixValues
import MuonOutlier.Shell

/-! Actual finite-width matrix optima for arbitrary couplings of a
bounded radius with a uniform direction. -/
namespace MuonOutlier.ShellMatrix
open MeasureTheory Set Filter SphereGain MatrixBlockObjective SpectralSequence SpectralMatrixLimit
open scoped Topology BigOperators
noncomputable section

variable {n : ℕ} {J F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
abbrev E (n : ℕ) := MatrixBlockObjective.Input (Fin n)
abbrev Pair (n : ℕ) := ℝ × Direction n

def update (Q : Fin n → F) : E n →L[ℝ] F :=
  ∑ i, (EuclideanSpace.proj i).smulRight (Q i)

theorem update_apply (Q : Fin n → F) (x : E n) : update Q x = act Q x := by
  simp [update,act]

def cols (q : E n →L[ℝ] F) (i : Fin n) : F := q (EuclideanSpace.single i 1)

theorem cols_update (Q : Fin n → F) : cols (update Q)=Q := by
  funext j
  simp [cols,update_apply,act,PiLp.single_apply,ite_smul]

theorem update_cols (q : E n →L[ℝ] F) : update (cols q) = q := by
  apply ContinuousLinearMap.ext
  intro x
  have h : (∑ i, x i • EuclideanSpace.single i (1:ℝ)) = x := by
    ext j
    change EuclideanSpace.projₗ j (∑ i, x i • EuclideanSpace.single i (1:ℝ)) = x j
    simp [PiLp.single_apply,mul_ite]
  rw [update_apply]
  calc
    _ = q (∑ i, x i • EuclideanSpace.single i (1:ℝ)) := by simp [act,cols]
    _ = q x := congrArg q h

def pairing (L : Layout J n) (P : Fin n → F) : (E n →L[ℝ] F) →ₗ[ℝ] ℝ where
  toFun q := ∑ i, L.level (tag L i)*inner ℝ (P i) (cols q i)
  map_add' q₁ q₂ := by simp [cols,inner_add_right,mul_add,Finset.sum_add_distrib]
  map_smul' r q := by
    simp only [cols,smul_apply,real_inner_smul_right, RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def inputLaw (ν : Measure (Pair n)) (R : Pair n → ℝ) : Measure (E n) :=
  ν.map (fun w => R w • w.2.val)

def shellLaw (ν : Measure (Pair n)) : Measure (E n) := inputLaw ν Prod.fst

theorem unitLaw {ν : Measure (Pair n)} (hu : ν.map Prod.snd = uniformSphere n) :
    inputLaw ν (fun _ => 1)=ambientSphere n := by
  simp only [inputLaw,one_smul,ambientSphere,← hu]
  rw [Measure.map_map measurable_subtype_coe measurable_snd]
  rfl

theorem gain_cols {ν : Measure (Pair n)} (L : Layout J n) (P : Fin n → F)
    (q : E n →L[ℝ] F) (R : Pair n → ℝ) (hr : Measurable R) (hR : 0 ≤ᵐ[ν] R) (B : ℝ) :
    Shell.gain ν (pairing L P) (fun w : Pair n => w.2.val) R B q =
      -rectLoss (inputLaw ν R) 1 B (L.level ∘ tag L) P (cols q) := by
  have hm : Measurable (fun w : Pair n => R w • w.2.val) :=
    hr.smul (measurable_subtype_coe.comp measurable_snd)
  unfold Shell.gain rectLoss inputLaw
  rw [integral_map hm.aemeasurable (by unfold hinge; fun_prop)]
  have he : (∫ x : Pair n, Shell.cost (R x) ‖q x.2.val‖ ∂ν) =
      ∫ x : Pair n, hinge 1 ‖act (cols q) (R x • x.2.val)‖ ∂ν := by
    apply integral_congr_ae
    filter_upwards [hR] with x hx
    rw [← update_apply, update_cols, map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx]
    simp [Shell.cost,hinge]
  rw [he]
  change (∑ i, (L.level ∘ tag L) i * inner ℝ (P i) (cols q i)) - B*_ = -(B*_ - _)
  ring

theorem free_rep (ν : Measure (Pair n)) (L : Layout J n) (P : Fin n → F)
    (R : Pair n → ℝ) (hr : Measurable R) (hR : 0 ≤ᵐ[ν] R) (B : ℝ) :
    Shell.value ν (pairing L P) (fun w : Pair n => w.2.val) univ R B =
      free (inputLaw ν R) 1 B L P := by
  apply le_antisymm <;> apply iSup_le
  · intro q
    exact le_iSup_of_le (cols q.val)
      (le_of_eq (congrArg (fun x : ℝ => (x:EReal)) (gain_cols L P q.val R hr hR B)))
  · intro Q
    apply le_iSup_of_le (⟨update Q,mem_univ _⟩ : (Set.univ : Set (E n →L[ℝ] F)))
    rw [gain_cols L P _ R hr hR B,cols_update]

theorem polar_rep (ν : Measure (Pair n)) (L : Layout J n) (P : Fin n → F)
    (R : Pair n → ℝ) (hr : Measurable R) (hR : 0 ≤ᵐ[ν] R) (B : ℝ) :
    Shell.value ν (pairing L P) (fun w : Pair n => w.2.val) (Shell.ray (update P)) R B =
      polar (inputLaw ν R) 1 B L P := by
  have hc (t : ℝ) : cols (t • update P) = fun i => t • P i := by
    funext i
    exact congrArg (t • ·) (congrFun (cols_update P) i)
  apply le_antisymm <;> apply iSup_le
  · rintro ⟨q,t,ht,rfl⟩
    apply le_iSup_of_le (⟨t,ht⟩ : Ici (0:ℝ))
    rw [gain_cols L P _ R hr hR B,hc]
  · intro t
    apply le_iSup_of_le (⟨(t:ℝ) • update P,t,t.property,rfl⟩ : Shell.ray (update P))
    rw [gain_cols L P _ R hr hR B,hc]

/-- F.1 at finite width, both extended suprema simultaneously. The
radius–angle law is a general coupling with uniform angular marginal. -/
theorem finite_sandwich (ν : Measure (Pair n)) [IsProbabilityMeasure ν]
    (hu : ν.map Prod.snd = uniformSphere n) (L : Layout J n) (P : Fin n → F)
    {l h B : ℝ} (hl : 0<l) (hlh : l≤h)
    (hb : ∀ᵐ w ∂ν, l ≤ w.1 ∧ w.1 ≤ h) (hB : 0≤ B) :
    (free (ambientSphere n) 1 (h*B) L P / (h:EReal) ≤ free (shellLaw ν) 1 B L P ∧
      free (shellLaw ν) 1 B L P ≤ free (ambientSphere n) 1 (l*B) L P / (l:EReal)) ∧
    (polar (ambientSphere n) 1 (h*B) L P / (h:EReal) ≤ polar (shellLaw ν) 1 B L P ∧
      polar (shellLaw ν) 1 B L P ≤ polar (ambientSphere n) 1 (l*B) L P / (l:EReal)) := by
  have hz : AEStronglyMeasurable (fun w : Pair n => w.2.val) ν :=
    (continuous_subtype_val.comp continuous_snd).aestronglyMeasurable
  have hunit : ∀ᵐ w : Pair n ∂ν, ‖w.2.val‖=1 := ae_of_all _ fun w => mem_sphere_zero_iff_norm.mp w.2.property
  have hpos : 0 ≤ᵐ[ν] (Prod.fst : Pair n → ℝ) := hb.mono fun _ hw => hl.le.trans hw.1
  have hone : 0 ≤ᵐ[ν] (fun _ : Pair n => (1:ℝ)) := ae_of_all _ fun _ => zero_le_one
  have hf := Shell.sandwich (pairing L P) univ Shell.scales_univ hz hunit
    measurable_fst.aestronglyMeasurable hl hlh (hb.mono fun _ => And.left) (hb.mono fun _ => And.right) hB
  have hp := Shell.sandwich (pairing L P) (Shell.ray (update P)) (Shell.scales_ray _) hz hunit
    measurable_fst.aestronglyMeasurable hl hlh (hb.mono fun _ => And.left) (hb.mono fun _ => And.right) hB
  simp only [free_rep ν L P _ measurable_const hone, free_rep ν L P _ measurable_fst hpos,unitLaw hu] at hf
  simp only [polar_rep ν L P _ measurable_const hone, polar_rep ν L P _ measurable_fst hpos,unitLaw hu] at hp
  exact ⟨hf,hp⟩


/-- Rescaling a budget by a shrinking shell endpoint. -/
def endpointBudget (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1)) (B : Budget) : Budget where
  slope n := r n * B.slope n
  b := B.b
  nonneg := B.nonneg
  growth := (Shell.rescaled_budget hr B.growth B.rate).1
  rate := (Shell.rescaled_budget hr B.growth B.rate).2

/-- Transfer of both finiteness and the real limit under the extended-real
endpoint comparison. -/
theorem transfer_limit (B : Budget) (lo hi : ℕ → ℝ) (hl : Tendsto lo atTop (𝓝 1))
    (hh : Tendsto hi atTop (𝓝 1)) (S : ℕ → ℝ → EReal) (W : ℕ → EReal) (v : ℝ)
    (hs : ∀ b : Budget, b.b = B.b → FiniteLimit (fun n => S n (b.slope n)) v)
    (hw : ∀ᶠ n in atTop, S n (hi n * B.slope n)/(hi n : EReal) ≤ W n ∧
      W n ≤ S n (lo n * B.slope n)/(lo n : EReal)) : FiniteLimit W v := by
  have hhi := hs (endpointBudget hi hh B) rfl
  have hlo := hs (endpointBudget lo hl B) rfl
  apply Shell.shell_limit_from_endpoints hh hl hhi.2 hlo.2
  filter_upwards [hw,hhi.1,hlo.1] with n hn h₁ h₂
  rw [EReal.coe_div,EReal.coe_div,EReal.coe_toReal h₁.2 h₁.1,EReal.coe_toReal h₂.2 h₂.1]
  exact hn

/-- The squeeze in F.1 uses just the angular marginal and the endpoints;
all possible dependence is encoded by the coupling ν. Finite-width
normalization and the probability condition are only needed eventually. -/
theorem shrinking_from_sphere {Y : ℕ → Type*}
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, InnerProductSpace ℝ (Y n)]
    (L : ∀ n, Layout J n) (P : ∀ n, Fin n → Y n) (B : Budget)
    (ν : ∀ n, Measure (Pair n)) (lo hi : ℕ → ℝ)
    (hlo : Tendsto lo atTop (𝓝 1)) (hhi : Tendsto hi atTop (𝓝 1))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) ∧ (ν n).map Prod.snd = uniformSphere n ∧
      lo n ≤ hi n ∧ ∀ᵐ w ∂ν n, lo n ≤ w.1 ∧ w.1 ≤ hi n)
    (v : ℝ)
    (hf : ∀ b : Budget, b.b = B.b →
      FiniteLimit (fun n => free (ambientSphere n) 1 (b.slope n) (L n) (P n)) v)
    (hp : ∀ b : Budget, b.b = B.b →
      FiniteLimit (fun n => polar (ambientSphere n) 1 (b.slope n) (L n) (P n)) 1) :
    FiniteLimit (fun n => free (shellLaw (ν n)) 1 (B.slope n) (L n) (P n)) v ∧
    FiniteLimit (fun n => polar (shellLaw (ν n)) 1 (B.slope n) (L n) (P n)) 1 ∧
    Tendsto (fun n => (free (shellLaw (ν n)) 1 (B.slope n) (L n) (P n)).toReal -
      (polar (shellLaw (ν n)) 1 (B.slope n) (L n) (P n)).toReal) atTop (𝓝 (v-1)) := by
  have habt := hν.and ((hlo.eventually (lt_mem_nhds zero_lt_one)).and (B.growth.eventually_ge_atTop 0))
  have hs := habt.mono (fun n hn => by
    have := hn.1.1
    exact finite_sandwich (ν n) hn.1.2.1 (L n) (P n) hn.2.1 hn.1.2.2.1 hn.1.2.2.2 hn.2.2)
  have hfull := transfer_limit B lo hi hlo hhi
    (fun n s => free (ambientSphere n) 1 s (L n) (P n)) _ v hf (hs.mono (fun _ => And.left))
  have hpolar := transfer_limit B lo hi hlo hhi
    (fun n s => polar (ambientSphere n) 1 s (L n) (P n)) _ 1 hp (hs.mono (fun _ => And.right))
  exact ⟨hfull,hpolar,hfull.2.sub hpolar.2⟩

end
end MuonOutlier.ShellMatrix

