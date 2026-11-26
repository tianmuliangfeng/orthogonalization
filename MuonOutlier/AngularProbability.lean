import MuonOutlier.BlockProbability

/-! Contraction from Gaussian block energies to their proportions. The
normalization has a singularity at total energy zero. In the closed-set
bound the entire singular hyperplane is added before applying G.2. -/
namespace MuonOutlier.AngularProbability
open Filter Set MeasureTheory BlockDual BlockProbability
open scoped Topology ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι]

def total (z : ι → ℝ) : ℝ := ∑ i, z i

def proportions (z : ι → ℝ) (i : ι) : ℝ := z i / total z

def simplexRate (θ u : ι → ℝ) : EReal :=
  if (∀ i, 0 < u i) ∧ total u = 1 then (angularRate θ u : EReal) else ⊤

theorem continuous_total : Continuous (total (ι:=ι)) :=
  continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem measurable_proportions : Measurable (proportions (ι:=ι)) :=
  measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).div continuous_total.measurable)

theorem continuousAt_proportions {z : ι → ℝ} (h : total z ≠ 0) : ContinuousAt proportions z :=
  continuousAt_pi.mpr (fun i => (continuous_apply i).continuousAt.div continuous_total.continuousAt h)

theorem open_lift {O : Set (ι → ℝ)} (hO : IsOpen O) :
    IsOpen {z | total z ≠ 0 ∧ proportions z ∈ O} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,ho⟩
  exact (continuous_total.continuousAt.eventually_ne hz).and
    ((continuousAt_proportions hz).preimage_mem_nhds (hO.mem_nhds ho))

theorem closed_lift {F : Set (ι → ℝ)} (hF : IsClosed F) :
    IsClosed {z | total z = 0 ∨ proportions z ∈ F} := by
  have h := open_lift hF.isOpen_compl
  convert h.isClosed_compl using 1
  ext z
  simp only [mem_ofPred_eq, mem_compl_iff]
  tauto

theorem rate_at_simplex {θ u : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hs : total θ = 1)
    (hu : ∀ i, 0 < u i) (hm : total u = 1) : extendedRate θ u = simplexRate θ u := by
  have hh := gaussian_rate_decomposition hθ hu hs hm zero_lt_one
  simp [radialRate] at hh
  simp [extendedRate, simplexRate,hu,hm,hh]

variable [Nonempty ι]

theorem rate_contraction {θ z : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hs : total θ = 1)
    (hz : ∀ i, 0 < z i) : simplexRate θ (proportions z) ≤ extendedRate θ z := by
  have ht : 0 < total z := Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty
  have hu i : 0 < proportions z i := div_pos (hz i) ht
  have hm : total (proportions z) = 1 := by
    simp only [total, proportions, ← Finset.sum_div]
    exact div_self ht.ne'
  have he : (fun i => total z * proportions z i) = z := by
    funext i
    unfold proportions
    field_simp
  have hr := gaussian_rate_decomposition hθ hu hs hm ht
  rw [he] at hr
  have hn : 0 ≤ radialRate (total z) := by
    unfold radialRate
    linarith [Real.log_le_sub_one_of_pos ht]
  unfold simplexRate extendedRate
  rw [ite_eq_left (show (∀ i, 0 < proportions z i) ∧ total (proportions z) = 1 from ⟨hu,hm⟩),
    ite_eq_left hz]
  exact EReal.coe_le_coe_iff.mpr (hr ▸ le_add_of_nonneg_left hn)

/-- For an arbitrary sequence of block-energy laws satisfying G.2, the
actual pushforward by division by the total obeys the angular LDP. -/
theorem normalize_ldp (μ : ℕ → Measure (ι → ℝ)) {θ : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : total θ = 1)
    (hl : ∀ O, IsOpen O → -(⨅ z : O, extendedRate θ z) ≤
      liminf (fun n => normalizedLog n (μ n O)) atTop)
    (hu : ∀ F, IsClosed F → limsup (fun n => normalizedLog n (μ n F)) atTop ≤
      -(⨅ z : F, extendedRate θ z)) :
    (∀ O, IsOpen O → -(⨅ u : O, simplexRate θ u) ≤
      liminf (fun n => normalizedLog n (((μ n).map proportions) O)) atTop) ∧
    (∀ F, IsClosed F → limsup (fun n => normalizedLog n (((μ n).map proportions) F)) atTop ≤
      -(⨅ u : F, simplexRate θ u)) ∧
    ∀ b : ℝ, IsCompact {u | simplexRate θ u ≤ b} := by
  refine ⟨?_, ?_, ?_⟩
  · intro O hO
    let A := {z | total z ≠ 0 ∧ proportions z ∈ O}
    have hI : (⨅ z : A, extendedRate θ z) ≤ ⨅ u : O, simplexRate θ u := by
      apply le_iInf
      intro u
      by_cases hp : (∀ i, 0 < u.val i) ∧ total u.val = 1
      · have he : proportions u.val = u.val := by funext i; simp [proportions,hp.2]
        have hm : u.val ∈ A := ⟨hp.2 ▸ one_ne_zero, he.symm ▸ u.property⟩
        exact iInf_le_of_le (⟨u.val,hm⟩ : A) (rate_at_simplex hθ hs hp.1 hp.2).le
      · simp [simplexRate,hp]
    apply (EReal.neg_le_neg_iff.mpr hI).trans ((hl A (open_lift hO)).trans _)
    refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with n
    rw [Measure.map_apply measurable_proportions hO.measurableSet]
    exact normalizedLog_mono n (measure_mono (fun _ hz => hz.2))
  · intro F hF
    let A := {z | total z = 0 ∨ proportions z ∈ F}
    have hI : (⨅ u : F, simplexRate θ u) ≤ ⨅ z : A, extendedRate θ z := by
      apply le_iInf
      intro z
      by_cases hp : ∀ i, 0 < z.val i
      · have ht : 0 < total z.val := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
        have hm : proportions z.val ∈ F := z.property.resolve_left ht.ne'
        exact iInf_le_of_le (⟨proportions z.val,hm⟩ : F) (rate_contraction hθ hs hp)
      · simp [extendedRate,hp]
    apply le_trans _ ((hu A (closed_lift hF)).trans (EReal.neg_le_neg_iff.mpr hI))
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with n
    rw [Measure.map_apply measurable_proportions hF.measurableSet]
    exact normalizedLog_mono n (measure_mono (fun _ hz => Or.inr hz))
  · intro b
    have he : {u | simplexRate θ u ≤ b} = angularSet θ b := by
      ext u
      by_cases hp : (∀ i, 0 < u i) ∧ total u = 1
      · simp [simplexRate, angularSet,hp,show ∑ i, u i = 1 from hp.2]
      · have hno : u ∉ angularSet θ b := fun h => hp ⟨h.1,h.2.1⟩
        simp [simplexRate,hp,hno]
    rw [he]
    exact (angularSet_compact_convex hθ hs).1

/-- The sphere block-energy large deviations in the normalized independent
Gamma representation, with no large-deviation assumptions as inputs. -/
theorem normalized_gamma_ldp {θ : ι → ℝ} {q : ℕ → ι → ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : total θ = 1)
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (θ i))) :
    let ν := fun n : ℕ => (blockLaw n (q n) (fun _ => (n:ℝ)/2)).map proportions
    (∀ O, IsOpen O → -(⨅ u : O, simplexRate θ u) ≤
      liminf (fun n => normalizedLog n (ν n O)) atTop) ∧
    (∀ F, IsClosed F → limsup (fun n => normalizedLog n (ν n F)) atTop ≤
      -(⨅ u : F, simplexRate θ u)) ∧
    ∀ b : ℝ, IsCompact {u | simplexRate θ u ≤ b} := by
  obtain ⟨hl, hu, _⟩ := gaussian_block_ldp hθ hq
  exact normalize_ldp _ hθ hs hl hu

end
end MuonOutlier.AngularProbability
