import MuonOutlier.BlockDual

/-! The blockwise quadratic objective and the two normal-cone tests of Proposition A.2.
The coefficient `k j` absorbs the factor ε θⱼ dⱼ. -/
namespace MuonOutlier.DirectionalBlock
open Set Filter Real BlockDual
open scoped Topology BigOperators
noncomputable section
variable {J : Type*} [Fintype J]

def objective (s k x : J → ℝ) : ℝ := ∑ i, (s i * x i - k i * x i ^ 2 / 2)
def massScale (k : J → ℝ) (t : ℝ) : ℝ := 1 - t * ∑ i, k i
def shifted (s k : J → ℝ) (t : ℝ) (i : J) : ℝ := (s i - t*k i) / massScale k t

theorem shift_normalized [Nonempty J] {s k : J → ℝ} {t : ℝ}
    (hs : ∑ i, s i = 1) (h : ∀ i, t*k i < s i) :
    0 < massScale k t ∧ (∀ i, 0 < shifted s k t i) ∧ ∑ i, shifted s k t i = 1 := by
  have hsum : ∑ i, (s i-t*k i) = massScale k t := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, massScale]
  have hpos : 0 < massScale k t := hsum ▸ Finset.sum_pos (fun i _ => sub_pos.mpr (h i)) Finset.univ_nonempty
  refine ⟨hpos, fun i => div_pos (sub_pos.mpr (h i)) hpos, ?_⟩
  simp only [shifted, div_eq_mul_inv, ← Finset.sum_mul, hsum, mul_inv_cancel₀ hpos.ne']

theorem feasible_segment {K : Set (J → ℝ)} (hK : ∀ z ∈ K, ∀ i, 0 ≤ z i)
    {x y : J → ℝ} (hx : Feasible K x) (hy : Feasible K y)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    Feasible K (fun i => (1-a)*x i+a*y i) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (hx.1 i))
    (mul_nonneg ha.1 (hy.1 i)), ?_⟩
  intro u hu
  have hterm (i : J) : u i*((1-a)*x i+a*y i)^2 ≤
      (1-a)*(u i*x i^2)+a*(u i*y i^2) := by
    have hnn := mul_nonneg (hK u hu i) (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (sq_nonneg (x i-y i)))
    nlinarith only [hnn]
  unfold energy
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hxy := add_le_add (mul_le_mul_of_nonneg_left (hx.2 u hu) (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left (hy.2 u hu) ha.1)
  unfold energy at hxy
  exact h.trans (hxy.trans_eq (by ring))

theorem expansion (s k y : J → ℝ) (t a : ℝ) :
    objective s k (fun i => (1-a)*t+a*y i) - objective s k (fun _ => t) =
    a * (∑ i, (s i-t*k i)*(y i-t)) - a^2*(∑ i, k i*(y i-t)^2/2) := by
  unfold objective
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A constant scale maximizes the concave quadratic exactly when it supports
the feasible region in the normalized gradient direction. -/
theorem endpoint_test {K : Set (J → ℝ)} {s k : J → ℝ} {t : ℝ}
    (hK : ∀ z ∈ K, ∀ i, 0 ≤ z i) (hk : ∀ i, 0 ≤ k i)
    (hc : 0 < massScale k t) (hfeas : Feasible K (fun _ => t)) :
    (∀ y, Feasible K y → objective s k y ≤ objective s k (fun _ => t)) ↔
      ∀ y, Feasible K y → gain (shifted s k t) y ≤ gain (shifted s k t) (fun _ => t) := by
  have hid (y : J → ℝ) : ∑ i, (s i-t*k i)*(y i-t) =
      massScale k t * (gain (shifted s k t) y - gain (shifted s k t) (fun _ => t)) := by
    unfold gain shifted
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hc.ne']
  constructor
  · intro h y hy
    let L := ∑ i, (s i-t*k i)*(y i-t)
    let C := ∑ i, k i*(y i-t)^2/2
    have he : ∀ᶠ a in 𝓝[>] (0:ℝ), L - a*C ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with a ha
      have hobj := h _ (feasible_segment hK hfeas hy ⟨ha.1.le,ha.2.le⟩)
      have hdiff := expansion s k y t a
      change _ = a*L-a^2*C at hdiff
      by_contra! hbad
      nlinarith only [hobj,hdiff,mul_pos ha.1 hbad]
    have hl : L ≤ 0 := by
      have ht : Tendsto (fun a : ℝ => L-a*C) (𝓝[>] 0) (𝓝 (L-0*C)) :=
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using le_of_tendsto ht he
    rw [show L = _ from hid y] at hl
    by_contra! hbad
    exact (not_lt_of_ge hl) (mul_pos hc (sub_pos.mpr hbad))
  · intro h y hy
    have hg := (hid y).trans_le (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr (h y hy)))
    have hn : 0 ≤ ∑ i, k i*(y i-t)^2/2 :=
      Finset.sum_nonneg (fun i _ => div_nonneg (mul_nonneg (hk i) (sq_nonneg _)) (by norm_num))
    have he := expansion s k y t 1
    simp only [sub_self,zero_mul,one_mul,one_pow,zero_add] at he
    linarith

theorem angular_criterion [Nonempty J] {s k θ : J → ℝ} {b : ℝ}
    (hs : ∑ i, s i = 1) (hθ : ∀ i, 0 < θ i) (ht : ∑ i, θ i = 1)
    (hb : 0 ≤ b) (hk : ∀ i, 0 ≤ k i) (hsmall : ∀ i, k i < s i) :
    (∀ y, Feasible (angularSet θ b) y → objective s k y ≤ objective s k (fun _ => 1)) ↔
      angularRate θ (shifted s k 1) ≤ b := by
  obtain ⟨hc,hp,hps⟩ := shift_normalized (t:=1) hs (by simpa using hsmall)
  have hf : Feasible (angularSet θ b) (fun _ => 1) := ⟨fun _ => zero_le_one, fun _ hu => by
    simpa [energy] using hu.2.1.le⟩
  rw [endpoint_test (fun _ hz i => (hz.1 i).le) hk hc hf]
  obtain ⟨u,_,_,_,_,hm,_,hcrit⟩ := angular_optimum hp hps hθ ht hb
  have he : gain (shifted s k 1) (fun _ => 1) = 1 := by simp [gain,hps]
  rw [← hcrit]
  constructor
  · intro H
    apply le_antisymm
    · obtain ⟨y,hy,hyv⟩ := hm.1
      exact hyv ▸ (H y hy).trans_eq he
    · exact he.ge.trans (hm.2 ⟨_,hf,rfl⟩)
  · intro hv y hy
    exact (hm.2 ⟨_,hy,rfl⟩).trans_eq (hv.trans he.symm)

theorem gaussian_criterion [Nonempty J] {s k θ : J → ℝ} {H : ℝ}
    (hs : ∑ i, s i = 1) (hθ : ∀ i, 0 < θ i) (ht : ∑ i, θ i = 1)
    (hH : 1 ≤ H) (hk : ∀ i, 0 ≤ k i) (hsmall : ∀ i, k i < s i) :
    let t := sqrt (1/H)
    (∀ y, Feasible (gaussianSet θ (radialRate H)) y →
      objective s k y ≤ objective s k (fun _ => t)) ↔ shifted s k t = θ := by
  dsimp only
  let t := sqrt (1/H)
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one (zero_lt_one.trans_le hH)).mpr hH)
  obtain ⟨hc,hp,hps⟩ := shift_normalized hs (fun i => (mul_le_of_le_one_left (hk i) ht1).trans_lt (hsmall i))
  have hf := (gaussian_common_optimum hθ ht hH).1
  rw [endpoint_test (fun _ hz i => (hz.1 i).le) hk hc hf]
  have he : gain (shifted s k t) (fun _ => t) = t := by
    simp [gain, ← Finset.sum_mul, hps]
  constructor
  · intro h
    by_contra hn
    obtain ⟨z,_,_,_,_,hm,_,hstrict⟩ := gaussian_optimum_strict hp hps hθ ht hH hn
    obtain ⟨y,hy,hyv⟩ := hm.1
    exact (not_lt_of_ge ((h y hy).trans_eq he)) (hyv ▸ hstrict)
  · intro h y hy
    change gain (shifted s k t) y ≤ gain (shifted s k t) (fun _ => t)
    rw [he, h]
    exact (gaussian_flat_optimum hθ ht hH).2 ⟨_,hy,rfl⟩

end
end MuonOutlier.DirectionalBlock
