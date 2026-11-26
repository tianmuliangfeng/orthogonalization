import MuonOutlier.QuadraticSmallBallRotation
import MuonOutlier.UniformSlabPath

/-! For the independent Gaussian velocity along a rotation, the mean
absolute directional derivative is at most the Euclidean gradient norm. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory ProbabilityTheory Set Real Filter
open QuadraticSmallBall
open scoped ENNReal
noncomputable section

theorem gaussian_abs_linear {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    (∫ g, |∑ i, b i*g i| ∂white ι) ≤ sqrt (∑ i, (b i)^2) := by
  let X := fun g : ι → ℝ => ∑ i, b i * g i
  have hn : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hi (i : ι) : MemLp (fun t : ℝ => b i*t) 2 (gaussianReal 0 1) := hn.const_mul (b i)
  have hc (i : ι) : MemLp (fun g : ι → ℝ => b i*g i) 2 (white ι) :=
    (hi i).comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  have hx : MemLp X 2 (white ι) := memLp_finsetSum Finset.univ (fun i _ => hc i)
  have hm : (∫ g, X g ∂white ι) = 0 := by
    simp only [X, integral_finsetSum _ fun i _ => (hc i).integrable one_le_two, integral_const_mul,
      white, integral_eval, integral_id_gaussianReal, mul_zero,Finset.sum_const_zero]
  have hv := variance_sum_pi (Ω:=fun _ : ι => ℝ) (μ:=fun _ => gaussianReal 0 1) hi
  have hfun : (∑ i, fun g : ι → ℝ => b i * g i) = X := by ext g; simp [X]
  rw [hfun] at hv
  have hev (i : ι) : variance (fun t : ℝ => b i*t) (gaussianReal 0 1) = (b i)^2 := by
    simpa using variance_const_mul (μ:=gaussianReal 0 1) (X:=id) (b i)
  simp only [hev] at hv
  have hsq := variance_eq_sub hx
  change variance X (white ι) = (∫ g, (X g)^2 ∂white ι) - (∫ g, X g ∂white ι)^2 at hsq
  rw [hm,hv] at hsq
  have hpos := variance_nonneg (fun g => |X g|) (white ι)
  have ha : MemLp (fun g => |X g|) 2 (white ι) := hx.abs
  rw [variance_eq_sub ha] at hpos
  change 0 ≤ (∫ g, |X g|^2 ∂white ι) - (∫ g, |X g| ∂white ι)^2 at hpos
  simp only [sq_abs] at hpos
  exact Real.le_sqrt_of_sq_le (by change (∫ g, |X g| ∂white ι)^2 ≤ _; linarith)

theorem grad_energy {ι : Type*} [Fintype ι] (a : ι → ℝ) (g : ι → ℝ) {L : ℝ}
    (hL : 1 ≤ L) (ha : ∀ i, -1 ≤ a i ∧ a i ≤ L-1)
    (hS : halfQuad a g ∈ Ioo 0 1) :
    ∑ i, (a i*g i)^2 ≤ L*((∑ i, (g i)^2)+2) := by
  have hterm (i : ι) : (a i*g i)^2 ≤ (L-2)*(a i*(g i)^2)+(L-1)*(g i)^2 := by
    have hi : (a i)^2 ≤ (L-2)*a i+(L-1) := by
      nlinarith [mul_nonneg (by linarith [(ha i).1] : 0 ≤ a i+1) (sub_nonneg.mpr (ha i).2)]
    nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (g i))]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hv : (∑ i, a i * (g i)^2) = 2*halfQuad a g := by
    unfold halfQuad
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv] at h
  have hh : (L-2)*(2*halfQuad a g) ≤ 2*L := by
    have := mul_nonneg (by linarith : 0 ≤ L) (sub_nonneg.mpr hS.2.le)
    nlinarith [hS.1]
  linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (g i))]

theorem rotated_quad_deriv {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) (t : ℝ) :
    HasDerivAt (fun u => halfQuad a (rotatePair u p).1) (mixedQuad a (rotatePair t p)) t := by
  have hcoord (i : ι) : HasDerivAt (fun u => (rotatePair u p).1 i) ((rotatePair t p).2 i) t := by
    simpa only [rotatePair, Pi.add_apply] using! ((Real.hasDerivAt_cos t).mul_const (p.1 i)).add
      ((Real.hasDerivAt_sin t).mul_const (p.2 i))
  unfold halfQuad mixedQuad
  convert! HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => ((hcoord i).pow 2).const_mul (a i/2)) using 1
  exact Finset.sum_congr rfl fun i _ => by ring

end
end MuonOutlier.UniformSlab
