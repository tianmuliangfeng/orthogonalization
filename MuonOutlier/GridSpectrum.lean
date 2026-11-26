import MuonOutlier.DyadicCells
import MuonOutlier.SpectralStability

/-! Equal-width embeddings of finite spectra on the Lebesgue unit interval. -/
namespace MuonOutlier.GridSpectrum
open Set MeasureTheory Filter Real DyadicSpectrum SpectralStability
open scoped ENNReal BigOperators Topology
noncomputable section

def cell (n : ℕ) (i : Fin n) := Ico ((i:ℝ)/n) (((i:ℝ)+1)/n)

def step {n : ℕ} (a : Fin n → ℝ) (t : ℝ) := ∑ i, (cell n i).indicator (fun _ => a i) t

theorem cell_subset {n : ℕ} (i : Fin n) : cell n i ⊆ Ico 0 1 := by
  have hn : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi : (i:ℝ)+1≤n := by exact_mod_cast i.isLt
  exact fun t ht => ⟨(by positivity : 0≤(i:ℝ)/n).trans ht.1,ht.2.trans_le ((div_le_one hn).mpr hi)⟩

theorem cell_mass {n : ℕ} (i : Fin n) : unitLaw.real (cell n i)=1/n := by
  have hn : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [Measure.real,unitLaw,Measure.restrict_apply (show MeasurableSet (cell n i) from measurableSet_Ico),
    inter_eq_self_of_subset_left (cell_subset i),cell,Real.volume_Ico]
  rw [show ((i:ℝ)+1)/n-(i:ℝ)/n=1/n by ring,ENNReal.toReal_ofReal (by positivity)]

theorem cells_disjoint (n : ℕ) : Pairwise (fun i j : Fin n => Disjoint (cell n i) (cell n j)) := by
  intro i j hij
  have hn : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have H {u v : Fin n} (huv : u<v) : ((u:ℝ)+1)/n ≤ (v:ℝ)/n := by
    apply div_le_div_of_nonneg_right _ hn.le
    exact_mod_cast huv
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hl|hg
  · exact (not_lt_of_ge hj.1) (hi.2.trans_le (H hl))
  · exact (not_lt_of_ge hi.1) (hj.2.trans_le (H hg))

theorem has_cell {n : ℕ} (hn : 0<n) {t : ℝ} (ht : t∈Ico (0:ℝ) 1) :
    ∃ i : Fin n, t∈cell n i := by
  have hp : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hnt := mul_nonneg hp.le ht.1
  have hk : ⌊(n:ℝ)*t⌋₊ < n := (Nat.floor_lt hnt).mpr (by simpa using mul_lt_mul_of_pos_left ht.2 hp)
  refine ⟨⟨_,hk⟩, (div_le_iff₀ hp).mpr ?_,(lt_div_iff₀ hp).mpr ?_⟩
  · simpa [mul_comm] using Nat.floor_le hnt
  · simpa [mul_comm] using Nat.lt_floor_add_one ((n:ℝ)*t)

theorem step_on_cell {n : ℕ} (a : Fin n → ℝ) {t : ℝ} {i : Fin n} (ht : t∈cell n i) :
    step a t = a i := by
  unfold step
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem ht _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => (Set.disjoint_left.mp (cells_disjoint n hji)) hj ht) _
  · simp

theorem step_integrable {n : ℕ} (a : Fin n → ℝ) : Integrable (step a) unitLaw := by
  apply integrable_finsetSum
  intro i _
  exact (integrable_const _).indicator measurableSet_Ico

theorem step_integral {n : ℕ} (a : Fin n → ℝ) : (∫ t, step a t ∂unitLaw)=(∑ i, a i)/n := by
  unfold step
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator measurableSet_Ico),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (show MeasurableSet (cell n i) from measurableSet_Ico),setIntegral_const,cell_mass,smul_eq_mul]
  ring

theorem step_map_ae {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (f : ℝ→ℝ) :
    (fun t => f (step a t)) =ᵐ[unitLaw] step (f ∘ a) := by
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with t ht
  obtain ⟨i,hi⟩ := has_cell hn ht
  rw [step_on_cell _ hi,step_on_cell _ hi,Function.comp_apply]

theorem step_sq {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) :
    (∫ t, step a t ^ 2 ∂unitLaw) = (∑ i, a i ^ 2)/n :=
  (integral_congr_ae (step_map_ae hn a (fun z=>z^2))).trans (step_integral _)

theorem step_dist {n : ℕ} (hn : 0<n) (a b : Fin n → ℝ) :
    rms (fun i => a i-b i) = sqrt (∫ t, (step a t-step b t)^2 ∂unitLaw) := by
  unfold rms
  congr 1
  rw [←step_sq hn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ico (0:ℝ) 1) measurableSet_Ico] with t ht
  obtain ⟨i,hi⟩ := has_cell hn ht
  rw [step_on_cell _ hi,step_on_cell _ hi,step_on_cell _ hi]

end
end MuonOutlier.GridSpectrum
