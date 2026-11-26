import MuonOutlier.BinaryOptimum
import Mathlib.Topology.Order.MonotoneContinuity

/-! Dependence of the nonsaturated two-block scale ratio on the sphere
budget, including the endpoints of the equal-block example. -/
namespace MuonOutlier.TwoBlock
open Set Real
noncomputable section

theorem rate_parameter {θ : ℝ} (hθ : θ∈Ioo 0 1) :
    ∃ e : Ico θ 1 ≃o Ici (0:ℝ), ∀ t, (e t:ℝ)=rate θ t := by
  let f : Ico θ 1 → Ici (0:ℝ) := fun t=>⟨rate θ t,by
    have h := (rate_strict hθ).monotoneOn (show θ∈Ico θ 1 from ⟨le_rfl,hθ.2⟩) t.property t.property.1
    change 0≤rate θ t
    simpa only [rate,sub_self,mul_zero,add_zero,zero_div] using h⟩
  have hm : StrictMono f := fun x y h=>(rate_strict hθ) x.property y.property h
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨t,⟨ht,he⟩,_⟩ := upper_root hθ b.property
    exact ⟨⟨t,ht⟩,Subtype.ext he⟩
  exact ⟨hm.orderIsoOfSurjective f hs,fun _=>rfl⟩

/-- On the entire interval before saturation, the upper entropy root is
continuous and the ratio is strictly decreasing. The ratio representation
is the one in binary_optimum, evaluated before or at the upper transition. -/
theorem interpolation {θ s : ℝ} (hθ : 0<θ) (hθs : θ<s) (hs : s<1) :
    ∃ t : Ici (0:ℝ)→ℝ, Continuous t ∧ (∀ b,t b∈Ico θ 1 ∧ rate θ (t b)=b) ∧
      let ratio := fun b=>s*(1-t b)/(t b*(1-s))
      Continuous ratio ∧ StrictAnti ratio ∧
      (∀ b, b.val=0 → ratio b=s*(1-θ)/(θ*(1-s))) ∧ (∀ b,b.val=rate θ s → ratio b=1) := by
  have hθ' : θ∈Ioo 0 1 := ⟨hθ,hθs.trans hs⟩
  obtain ⟨e,he⟩ := rate_parameter hθ'
  let t := fun b : Ici (0:ℝ) => (e.symm b:ℝ)
  have ht : Continuous t := continuous_subtype_val.comp e.symm.continuous
  have hs0 : 0<s := hθ.trans hθs
  have hm : StrictMono t := fun _ _ h=>e.symm.strictMono h
  have hspec (b : Ici (0:ℝ)) : t b∈Ico θ 1 ∧ rate θ (t b)=b := by
    refine ⟨(e.symm b).property,?_⟩
    rw [←he (e.symm b),e.apply_symm_apply]
  have hp (b) : 0<t b := hθ.trans_le (hspec b).1.1
  refine ⟨t,ht,hspec,?_,?_,?_,?_⟩
  · exact (continuous_const.mul (continuous_const.sub ht)).div (ht.mul continuous_const)
      (fun b=>(mul_pos (hp b) (sub_pos.mpr hs)).ne')
  · intro b d hbd
    apply (div_lt_div_iff₀ (mul_pos (hp d) (sub_pos.mpr hs)) (mul_pos (hp b) (sub_pos.mpr hs))).mpr
    have hh := mul_lt_mul_of_pos_left (hm hbd) (mul_pos hs0 (sub_pos.mpr hs))
    nlinarith only [hh]
  · rintro b hb
    change s*(1-t b)/(t b*(1-s))=_
    have hzero : rate θ θ=0 := by simp [rate]
    rw [(rate_strict hθ').injOn (hspec b).1 ⟨le_rfl,hθ'.2⟩ ((hspec b).2.trans (hb.trans hzero.symm))]
  · rintro b hb
    change s*(1-t b)/(t b*(1-s))=1
    rw [(rate_strict hθ').injOn (hspec b).1 ⟨hθs.le,hs⟩ ((hspec b).2.trans hb)]
    exact div_self (mul_pos hs0 (sub_pos.mpr hs)).ne'

/-- The optimal ratio equals one on the whole saturated interval. Before
saturation it decreases strictly, and at the threshold it is continuous. -/
theorem optimal_ratios {θ s : ℝ} (hθ : 0<θ) (hθs : θ<s) (hs : s<1) :
    ∃ R : Ici (0:ℝ)→ℝ, Continuous R ∧
      StrictAntiOn R {b | (b:ℝ)≤rate θ s} ∧
      (∀ b : Ici (0:ℝ), (b:ℝ)=0 → R b=s*(1-θ)/(θ*(1-s))) ∧ (∀ b : Ici (0:ℝ),rate θ s≤(b:ℝ) → R b=1) ∧
      ∀ b : Ici (0:ℝ), ∃ v : ℝ, IsGreatest (BlockDual.gain (pair s) '' {y | BlockDual.Feasible (BlockDual.angularSet (pair θ) b) y}) v ∧
        ∀ y, BlockDual.Feasible (BlockDual.angularSet (pair θ) b) y →
          BlockDual.gain (pair s) y=v → y 0/y 1=R b := by
  have hm := rate_strict (θ:=θ) ⟨hθ,hθs.trans hs⟩
  have hs' : s∈Ico θ 1 := ⟨hθs.le,hs⟩
  have hθ' : θ∈Ico θ 1 := ⟨le_rfl,hθs.trans hs⟩
  have hz : rate θ θ=0 := by simp [rate]
  have hpos : 0≤rate θ s := hz ▸ hm.monotoneOn hθ' hs' hθs.le
  let endB : Ici (0:ℝ) := ⟨rate θ s,hpos⟩
  obtain ⟨t,_,ht,hg,ha,h0,hend⟩ := interpolation hθ hθs hs
  let g := fun b=>s*(1-t b)/(t b*(1-s))
  let R := fun b=>g (min b endB)
  have hts : t endB=s := hm.injOn (ht _).1 hs' (ht _).2
  refine ⟨R,hg.comp (continuous_id.min continuous_const),?_,?_,?_,?_⟩
  · intro b hb d hd hbd
    change b≤endB at hb
    change d≤endB at hd
    change g (min d endB)<g (min b endB)
    rw [min_eq_left hb,min_eq_left hd]
    exact ha hbd
  · intro b hb
    have hle : b≤endB := by change (b:ℝ)≤rate θ s; rw [hb]; exact hpos
    simpa only [R,min_eq_left hle,g] using h0 b hb
  · intro b hb
    change endB≤b at hb
    simpa only [R,min_eq_right hb,g] using hend endB rfl
  · intro b
    obtain ⟨u,hu,he,_,hv,hx⟩ := binary_optimum hθ hθs hs b.property
    have hut : t b=u := hm.injOn (ht b).1 hu ((ht b).2.trans he.symm)
    have hclip : t (min b endB)=min u s := by
      rcases le_total b endB with hl|hr
      · rw [min_eq_left hl,hut,min_eq_left ((hm.le_iff_le hu hs').mp (le_of_eq_of_le he hl))]
      · have hr' : rate θ s≤(b:ℝ) := hr
        rw [min_eq_right hr,hts,min_eq_right ((hm.le_iff_le hs' hu).mp (hr'.trans he.symm.le))]
    exact ⟨_,hv,fun y h hy=>by simpa only [R,g,hclip] using hx y h hy⟩

theorem equal_blocks_zero :
    sqrt (dual (2/3) (1/2))=sqrt 10/3 ∧
      (2/3:ℝ)*(1-1/2)/((1/2)*(1-2/3))=2 := by
  constructor
  · rw [show dual (2/3) (1/2)=(10:ℝ)/3^2 by norm_num [dual],sqrt_div (by norm_num),sqrt_sq (by norm_num : (0:ℝ)≤3)]
  · norm_num

end
end MuonOutlier.TwoBlock
