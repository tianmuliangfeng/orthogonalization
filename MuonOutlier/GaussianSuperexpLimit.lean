import MuonOutlier.GaussianSuperexpMatrix
import MuonOutlier.GaussianSuperexpRates
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Joint superexponential asymptotics of the rectangular Gaussian matrix optima. -/
namespace MuonOutlier.GaussianSuperexp
open Filter Asymptotics MatrixBlockObjective Real Set
open scoped Topology BigOperators
noncomputable section

variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]
    (a : (n : ℕ) → Fin n → ℝ) (P : (n : ℕ) → Fin n → F n) {B : ℕ → ℝ}

theorem eventual_upper (hp : ∀ᶠ n in atTop, 0<B n) (hb : Tendsto (rate B) atTop atTop)
    (ha : ∀ᶠ n in atTop, (∀ i, 0≤a n i) ∧ ∑ i,a n i=1)
    (hP : ∀ n, Orthonormal ℝ (P n)) {v : ℝ} (hv : 1<v) :
    ∀ᶠ n in atTop, freeGain (a n) (P n) (B n) ≤ ((v/speed B n:ℝ):EReal) := by
  filter_upwards [hp,ha,eventual_gate hp hb v hv,(speed_tendsto hb).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hB ha' hgate hs hn
  obtain ⟨k,hk,hg,hprice⟩ := hgate
  exact free_upper n hn _ ha'.1 ha'.2 _ (hP n) _ _ k hB.le (div_pos (by linarith) hs) hk hg hprice

theorem eventual_lower (hp : ∀ᶠ n in atTop, 0<B n) (hb : Tendsto (rate B) atTop atTop)
    (ha : ∀ᶠ n in atTop, ∑ i,a n i=1)
    (hP : ∀ n, Orthonormal ℝ (P n)) {v : ℝ} (hv : v<1) :
    ∀ᶠ n in atTop, ((v/speed B n:ℝ):EReal) ≤ polarGain (a n) (P n) (B n) := by
  obtain ⟨k,hk₀,hk₁⟩ := exists_between (max_lt hv zero_lt_one)
  have hk : 0<k := (le_max_right ..).trans_lt hk₀
  have hvk : v<k := (le_max_left ..).trans_lt hk₀
  let lam := (k^2+1)/4
  let u := (lam+1/2)/2
  have hks : k^2<1 := by nlinarith [mul_pos (sub_pos.mpr hk₁) (show 0<1+k by linarith)]
  have hkl : k^2/2<lam := by dsimp [lam]; linarith
  have hl : 0<lam := lt_of_le_of_lt (by positivity) hkl
  have hlu : lam<u := by dsimp [u,lam]; linarith
  have hu : u<1/2 := by dsimp [u,lam]; linarith
  let C := 1+(u-lam)⁻¹
  have hlim : Tendsto (fun n : ℕ => k-k*C*(B n*exp ((n:ℝ)*tiltCost u-lam*n/(k/speed B n)^2)))
      atTop (𝓝 k) := by
    simpa using tendsto_const_nhds.sub ((tilted_remainder (u:=u) hp hb hk hkl).const_mul (k*C))
  filter_upwards [hlim.eventually_const_lt hvk,ha,hp,(speed_tendsto hb).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hv' ha' hB hs hn
  let t := k/speed B n
  have ht : 0<t := div_pos hk hs
  have hpen := polar_hinge_upper (lam:=lam) (u:=u) hn ht hl hlu hu
  have htest : v/speed B n ≤ -rectLoss (law n) (1/sqrt n) (B n) (a n) (P n) (fun i => t • P n i) := by
    rw [polar_at n _ ha' _ (hP n) _ t ht.le]
    calc
      _ ≤ (k-k*C*(B n*exp ((n:ℝ)*tiltCost u-lam*n/t^2)))/speed B n := div_le_div_of_nonneg_right hv'.le hs.le
      _ = t-B n*(t*C*exp ((n:ℝ)*tiltCost u-lam*n/t^2)) := by dsimp only [t]; ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hpen hB.le) _
  exact (EReal.coe_le_coe_iff.mpr htest).trans (le_iSup (fun t : Ici (0:ℝ) =>
    ((-rectLoss (law n) (1/sqrt n) (B n) (a n) (P n) (fun i => (t:ℝ) • P n i) : ℝ):EReal)) ⟨t,ht.le⟩)

private theorem of_sandwich (V : ℕ → EReal) (hb : Tendsto (rate B) atTop atTop)
    (hl : ∀ v : ℝ, v<1 → ∀ᶠ n in atTop, ((v/speed B n : ℝ):EReal) ≤ V n)
    (hu : ∀ v : ℝ, 1<v → ∀ᶠ n in atTop, V n ≤ ((v/speed B n : ℝ):EReal)) :
    (∀ᶠ n in atTop, V n ≠ ⊥ ∧ V n ≠ ⊤) ∧
    ((fun n => (V n).toReal) ~[atTop] (fun n => (speed B n)⁻¹)) := by
  have hf : ∀ᶠ n in atTop, V n ≠ ⊥ ∧ V n ≠ ⊤ := by
    filter_upwards [hl 0 (by norm_num), hu 2 (by norm_num)] with n h1 h2
    exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1,ne_top_of_le_ne_top (EReal.coe_ne_top _) h2⟩
  refine ⟨hf,isEquivalent_of_tendsto_one ?_⟩
  change Tendsto (fun n => (V n).toReal/(speed B n)⁻¹) atTop (𝓝 1)
  simp only [div_inv_eq_mul]
  apply tendsto_order.2
  constructor
  · intro l h
    obtain ⟨w,hlw,hw⟩ := exists_between h
    filter_upwards [hl w hw,hf,(speed_tendsto hb).eventually_gt_atTop 0] with n hn hfin hs
    rw [← EReal.coe_toReal hfin.2 hfin.1] at hn
    exact hlw.trans_le ((div_le_iff₀ hs).mp (EReal.coe_le_coe_iff.mp hn))
  · intro v h
    obtain ⟨w,hw,hwv⟩ := exists_between h
    filter_upwards [hu w hw,hf,(speed_tendsto hb).eventually_gt_atTop 0] with n hn hfin hs
    rw [← EReal.coe_toReal hfin.2 hfin.1] at hn
    exact ((le_div_iff₀ hs).mp (EReal.coe_le_coe_iff.mp hn)).trans_lt hwv

/-- Corollary G.4, with arbitrary normalized nonnegative singular values at
each width and arbitrary output Hilbert spaces carrying the singular frame. -/
theorem joint_superexponential (hp : ∀ᶠ n in atTop, 0<B n) (hb : Tendsto (rate B) atTop atTop)
    (ha : ∀ᶠ n in atTop, (∀ i, 0≤a n i) ∧ ∑ i,a n i=1)
    (hP : ∀ n, Orthonormal ℝ (P n)) :
    let free := fun n => freeGain (a n) (P n) (B n)
    let polar := fun n => polarGain (a n) (P n) (B n)
    (∀ᶠ n in atTop, (free n ≠ ⊥ ∧ free n ≠ ⊤) ∧ (polar n ≠ ⊥ ∧ polar n ≠ ⊤)) ∧
    ((fun n => (free n).toReal) ~[atTop] (fun n => (polar n).toReal)) ∧
    ((fun n => (free n).toReal) ~[atTop] (fun n => (speed B n)⁻¹)) ∧
    ((fun n => (polar n).toReal) ~[atTop] (fun n => (speed B n)⁻¹)) := by
  have hl := fun v hv => eventual_lower a P hp hb (ha.mono fun _ h => h.2) hP (v:=v) hv
  have hu := fun v hv => eventual_upper a P hp hb ha hP (v:=v) hv
  have hf := of_sandwich (fun n => freeGain (a n) (P n) (B n)) hb
    (fun v hv => (hl v hv).mono fun _ h => h.trans (polar_le_free ..)) hu
  have ho := of_sandwich (fun n => polarGain (a n) (P n) (B n)) hb hl
    (fun v hv => (hu v hv).mono fun _ h => (polar_le_free ..).trans h)
  exact ⟨hf.1.and ho.1,hf.2.trans ho.2.symm,hf.2,ho.2⟩

end
end MuonOutlier.GaussianSuperexp

