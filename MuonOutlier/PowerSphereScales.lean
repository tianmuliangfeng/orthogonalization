import MuonOutlier.PowerSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Smoothness at the hinge and convergence of all near-optimal physical block scales. -/
namespace MuonOutlier.PowerSphere
open Set Filter Real MeasureTheory SpectralSequence MatrixBlockObjective SpectralMatrixLimit BlockDual
open scoped Topology
noncomputable section

theorem positive_power_derivative {p : ℝ} (hp : 1<p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t)^p) (p*(max 0 x)^(p-1)) x := by
  have hp0 := zero_lt_one.trans hp
  have hd : 0<p-1 := by linarith
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_left hx.le,zero_rpow hd.ne',mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_left hy.le,zero_rpow hp0.ne']
  · simp only [max_self,zero_rpow hd.ne',mul_zero]
    have hL : HasDerivWithinAt (fun t : ℝ => (max 0 t)^p) 0 (Iic 0) 0 := by
      exact ((hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt (s:=Iic (0:ℝ))).congr_of_mem
        (fun y hy => by rw [max_eq_left (show y≤0 from hy),zero_rpow hp0.ne']) (by simp)
    have hR : HasDerivWithinAt (fun t : ℝ => (max 0 t)^p) 0 (Ici 0) 0 := by
      have h := (hasDerivAt_rpow_const (x:=(0:ℝ)) (p:=p) (Or.inr hp.le)).hasDerivWithinAt (s:=Ici 0)
      rw [zero_rpow hd.ne',mul_zero] at h
      exact h.congr_of_mem (fun y hy => by rw [max_eq_right hy]) (by simp)
    exact (hL.hasFDerivWithinAt.union hR.hasFDerivWithinAt).hasFDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [max_eq_right hx.le]
    apply (hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [max_eq_right hy.le]

theorem profile_derivative {p : ℝ} (hp : 1<p) (c : ℝ) :
    HasDerivAt (profile p) (p*(max 0 (c-1))^(p-1)) c := by
  unfold profile
  simpa [Function.comp_def,Pi.sub_def] using
    (positive_power_derivative hp (c-1)).comp c ((hasDerivAt_id c).sub_const 1)

variable {J : Type*} [Fintype J] [Nonempty J]
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

theorem scales {p : ℝ} (hp : 1≤p) (D : Data J) (B : Budget)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    ∃ u, AngularLimit D B u ∧ ∀ x : ℕ → J → ℝ, ∀ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) →
      (∀ᶠ n in atTop, ∀ j, 0≤x n j) →
      (∀ᶠ n in atTop, (freeValue p (B.slope n) (D.layout n) (P n)).toReal-err n ≤
        -ProfileMatrix.rect (ambientSphere n) (profile p) (B.slope n)
          ((D.layout n).level ∘ tag (D.layout n)) (P n) (fun i => x n (tag (D.layout n) i) • P n i)) →
      Tendsto x atTop (𝓝 (fun j => D.mass j/(u j*sqrt (dualSq D.mass u)))) := by
  obtain ⟨u,hu,hd,hf,hg,hm,hu',hy,hzero,hthr,_,hscale⟩ :=
    AngularOptimum.angular_block_gain_and_scales (regime D B p hp)
  have hv : angValue D.theta D.mass B.b = sqrt (dualSq D.mass u) := hm.csSup_eq
  refine ⟨u,⟨hu,hd,hv,hf,hg,hm,hu',hy,hzero,hv.symm ▸ hthr⟩,?_⟩
  intro x err herr hx hnear
  apply hscale x err herr hx
  filter_upwards [eventual_values hp D B P hP,hnear,eventual_nonempty D,
    B.growth.eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ)] with n hn hclose hsize hb hpos
  cases n with
  | zero => omega
  | succ m =>
    rw [hn.1,EReal.toReal_coe,ProfileMatrix.aligned _ _ _ _ _ (hP _) (tag (D.layout _)) (x _),
      sphere_score (zero_lt_one.trans_le hp) D B (x _) hsize hb] at hclose
    exact hclose

end
end MuonOutlier.PowerSphere
