import MuonOutlier.DirectionalBlockBound

/-! A gain bracket in each of the unrestricted and ray classes bounds the
absolute change in their difference. The boolean flag is true on the ray. -/
namespace MuonOutlier.DirectionalBlock
open Filter Set
open scoped Topology
noncomputable section
def freeRayGap (V : Bool → ℕ → ℝ) (n : ℕ) := V false n - V true n

theorem bracket_at_width {L M R : Bool → ℕ → ℝ} (n : ℕ)
    (h : ∀ r, L r n ≤ M r n ∧ M r n ≤ R r n) :
    |freeRayGap M n - freeRayGap R n| ≤ max (R false n-L false n) (R true n-L true n) := by
  obtain ⟨hf,hf'⟩ := h false
  obtain ⟨hr,hr'⟩ := h true
  unfold freeRayGap
  exact abs_le.mpr ⟨by linarith [le_max_left (R false n-L false n) (R true n-L true n)],
    by linarith [le_max_right (R false n-L false n) (R true n-L true n)]⟩

theorem bracket_limsup {L M R : Bool → ℕ → ℝ} {l r : Bool → ℝ} {ε : ℝ}
    (hbr : ∀ᶠ n in atTop, ∀ ray, L ray n ≤ M ray n ∧ M ray n ≤ R ray n)
    (hL : ∀ ray, Tendsto (L ray) atTop (𝓝 (l ray)))
    (hR : ∀ ray, Tendsto (R ray) atTop (𝓝 (r ray)))
    (hbound : ∀ ray, r ray-l ray ≤ ε/2) :
    limsup (fun n => |freeRayGap M n - freeRayGap R n|) atTop ≤ ε/2 := by
  have ht := ((hR false).sub (hL false)).max ((hR true).sub (hL true))
  have hu := isCoboundedUnder_le_of_le atTop (fun n => abs_nonneg (freeRayGap M n-freeRayGap R n))
  have hv := isBoundedUnder_of_eventually_le
    ((ht.eventually_lt_const (lt_add_one _)).mono fun n h => h.le)
  have h := limsup_le_limsup (hbr.mono (fun n hn => bracket_at_width n hn)) hu hv
  exact h.trans (ht.limsup_eq.le.trans (max_le (hbound false) (hbound true)))

theorem bracket_vanishing {L M R : Bool → ℕ → ℝ} {v : Bool → ℝ}
    (hbr : ∀ᶠ n in atTop, ∀ ray, L ray n ≤ M ray n ∧ M ray n ≤ R ray n)
    (hL : ∀ ray, Tendsto (L ray) atTop (𝓝 (v ray)))
    (hR : ∀ ray, Tendsto (R ray) atTop (𝓝 (v ray))) :
    Tendsto (fun n => freeRayGap M n - freeRayGap R n) atTop (𝓝 0) := by
  have hM (ray) := tendsto_of_tendsto_of_tendsto_of_le_of_le' (hL ray) (hR ray)
    (hbr.mono (fun _ h => (h ray).1)) (hbr.mono (fun _ h => (h ray).2))
  simpa [freeRayGap] using ((hM false).sub (hM true)).sub ((hR false).sub (hR true))

theorem bracket_separated {L M R : Bool → ℕ → ℝ} {l r : Bool → ℝ} {ε : ℝ}
    (hbr : ∀ᶠ n in atTop, ∀ ray, L ray n ≤ M ray n ∧ M ray n ≤ R ray n)
    (hL : Tendsto (L false) atTop (𝓝 (l false)))
    (hR : Tendsto (R true) atTop (𝓝 (r true)))
    (hfree : r false-l false ≤ ε/2) (hgap : ε/2 < r false-r true) :
    ∃ c > 0, ∀ᶠ n in atTop, c ≤ freeRayGap M n := by
  let c := (l false-r true)/2
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨c,hc,?_⟩
  filter_upwards [hbr,(hL.sub hR).eventually_const_lt (show c < l false-r true by dsimp [c]; linarith)]
    with n h hn
  exact hn.le.trans (sub_le_sub (h false).1 (h true).2)

end
end MuonOutlier.DirectionalBlock
