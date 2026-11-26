import MuonOutlier.ShellMatrix

namespace MuonOutlier.DirectionalShell
open MeasureTheory Filter Set SphereGain ShellMatrix SpectralSequence MatrixBlockObjective
open scoped Topology
noncomputable section
variable {n : ℕ} {J F : Type*} [Fintype J] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
abbrev field (n : ℕ) := fun w : Pair n => w.2.val
def scales (ray : Bool) := GaussianOptimum.allowed (if ray then GaussianOptimum.common else (univ : Set (J → ℝ)))
def blockMap (L : Layout J n) (P : Fin n → F) (d : J → ℝ) := update (fun i => d (tag L i) • P i)
def charge (L : Layout J n) (w d : J → ℝ) := ∑ j, w j * (d j)^2 * fraction L j
def gain (ν : Measure (Pair n)) (L : Layout J n) (P : Fin n → F) (R : Pair n → ℝ)
    (B : ℝ) (w d : J → ℝ) := Shell.gain ν (pairing L P) (field n) R B (blockMap L P d) - charge L w d
def supGain (ν : Measure (Pair n)) (L : Layout J n) (P : Fin n → F) (R : Pair n → ℝ)
    (B : ℝ) (w : J → ℝ) (ray : Bool) : EReal :=
  ⨆ d : scales (J:=J) ray, ((gain ν L P R B w d.val : ℝ):EReal)

omit [Fintype J] in
private theorem scale_mem {d : J → ℝ} {r : ℝ} (hr : 0<r) (ray : Bool) (hd : d ∈ scales ray) :
    r • d ∈ scales ray := by
  obtain ⟨h₁,h₂⟩ := hd
  refine ⟨?_,fun i => mul_nonneg hr.le (h₂ i)⟩
  cases ray
  · exact mem_univ _
  · exact fun i j => congrArg (r * ·) (h₁ i j)

omit [Fintype J] in
private theorem scale_map (L : Layout J n) (P : Fin n → F) (d : J → ℝ) (r : ℝ) :
    blockMap L P (r • d) = r • blockMap L P d := by
  ext x
  simp [blockMap,update_apply,act,Finset.smul_sum,smul_smul,mul_left_comm]

private theorem rescale (ν : Measure (Pair n)) (L : Layout J n) (P : Fin n → F)
    {r : ℝ} (hr : 0<r) (B : ℝ) (w d : J → ℝ) :
    gain ν L P (fun _ => 1) (r*B) (fun j => w j / r) (r • d) =
      r * gain ν L P (fun _ => r) B w d := by
  simp only [gain,scale_map,Shell.gain_rescale _ _ _ hr,mul_sub]
  congr 1
  simp only [charge,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => by field_simp)

theorem constant_sup (ν : Measure (Pair n)) (L : Layout J n) (P : Fin n → F)
    {r : ℝ} (hr : 0<r) (B : ℝ) (w : J → ℝ) (ray : Bool) :
    supGain ν L P (fun _ => r) B w ray =
    supGain ν L P (fun _ => 1) (r*B) (fun j => w j/r) ray / (r:EReal) := by
  have hp : (0:EReal)<(r:EReal) := EReal.coe_pos.mpr hr
  apply le_antisymm
  · apply iSup_le
    intro d
    apply (EReal.le_div_iff_mul_le hp (EReal.coe_ne_top _)).mpr
    rw [← EReal.coe_mul,mul_comm,←rescale ν L P hr B w d.val]
    exact le_iSup (fun e : scales ray => ((gain ν L P (fun _ => 1) (r*B) (fun j=>w j/r) e.val:ℝ):EReal))
      ⟨r • d.val,scale_mem hr ray d.property⟩
  · apply (EReal.div_le_iff_le_mul hp (EReal.coe_ne_top _)).mpr
    apply iSup_le
    intro e
    let d : scales ray := ⟨r⁻¹ • e.val,scale_mem (inv_pos.mpr hr) ray e.property⟩
    have hr' : r • d.val = e.val := by simp [d,smul_smul,hr.ne']
    have hh := rescale ν L P hr B w d.val
    rw [hr'] at hh
    rw [hh,EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (le_iSup (fun x : scales ray =>
      ((gain ν L P (fun _=>r) B w x.val : ℝ):EReal)) d) hp.le

private theorem radius_mono (ν : Measure (Pair n)) [IsProbabilityMeasure ν]
    (L : Layout J n) (P : Fin n → F) {R S : Pair n → ℝ} (hmR : Measurable R) (hmS : Measurable S)
    {h B : ℝ} (hrs : R ≤ᵐ[ν] S) (hub : ∀ᵐ w ∂ν, S w ≤ h) (hh : 0 ≤ h) (hB : 0 ≤ B)
    (w : J → ℝ) (ray : Bool) : supGain ν L P S B w ray ≤ supGain ν L P R B w ray := by
  have hz : AEStronglyMeasurable (field n) ν := (continuous_subtype_val.comp continuous_snd).aestronglyMeasurable
  have hu : ∀ᵐ z ∂ν, ‖field n z‖ = 1 := ae_of_all _ (fun z => mem_sphere_zero_iff_norm.mp z.2.property)
  apply iSup_mono
  intro d
  apply EReal.coe_le_coe_iff.mpr
  apply sub_le_sub_right
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hB
  apply integral_mono_ae
    (Shell.integrable_cost hz hu hmR.aestronglyMeasurable (hrs.trans hub) hh _)
    (Shell.integrable_cost hz hu hmS.aestronglyMeasurable hub hh _)
  filter_upwards [hrs] with z hle using Shell.cost_mono hle (norm_nonneg _)

theorem finite_sandwich (ν : Measure (Pair n)) [IsProbabilityMeasure ν]
    (L : Layout J n) (P : Fin n → F) {lo hi B : ℝ} (hl : 0<lo) (hh : lo≤hi)
    (hb : ∀ᵐ z ∂ν, lo ≤ z.1 ∧ z.1 ≤ hi) (hB : 0≤B) (w : J → ℝ) (ray : Bool) :
    supGain ν L P (fun _ => 1) (hi*B) (fun j => w j/hi) ray / (hi:EReal) ≤
      supGain ν L P Prod.fst B w ray ∧ supGain ν L P Prod.fst B w ray ≤
      supGain ν L P (fun _ => 1) (lo*B) (fun j => w j/lo) ray / (lo:EReal) := by
  rw [←constant_sup ν L P (hl.trans_le hh),←constant_sup ν L P hl]
  exact ⟨radius_mono ν L P measurable_fst measurable_const (hb.mono fun _ h=>h.2)
    (ae_of_all _ fun _ => le_rfl) (hl.le.trans hh) hB w ray,
    radius_mono ν L P measurable_const measurable_fst (hb.mono fun _ h=>h.1)
    (hb.mono fun _ h=>h.2) (hl.le.trans hh) hB w ray⟩

end
end MuonOutlier.DirectionalShell
