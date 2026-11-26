import MuonOutlier.GaussianPhase

/-! Large-budget expansion of the limiting Gaussian gain ratio. -/
namespace MuonOutlier.LargeBudget
open Set Real Filter Asymptotics
open scoped Topology BigOperators
open MuonOutlier.BlockDual MuonOutlier.GaussianPhase
variable {ι : Type*} [Fintype ι]

/-- Relative entropy in the normalization of Corollary H.2. -/
noncomputable def divergence (θ u : ι → ℝ) := ∑ i, θ i*log (θ i/u i)

/-- The KKT equation, with t = sqrt α, gives a bounded error in each
unnormalized energy and a sharper bound after division by their sum. -/
theorem energy_localization {θ s z : ι → ℝ} {t m : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i)
    (hθ1 : ∑ i, θ i = 1) (hs1 : ∑ i, s i = 1)
    (ht : 0 ≤ t) (hn : ∀ i, θ i ≤ z i)
    (hk : ∀ i, z i^2 - θ i*z i = t^2*s i^2)
    (hm : ∑ i, z i = m) (hm2 : 2 ≤ m) :
    ∀ i, s i/2 ≤ z i/m ∧ |z i/m-s i| ≤ (θ i+s i)/m := by
  have hmp : 0 < m := by linarith
  have hbox i : t*s i ≤ z i ∧ z i ≤ t*s i + θ i := by
    have hz := (hθ i).le.trans (hn i)
    have he := hk i
    have ht0 := mul_nonneg ht (hs i).le
    constructor
    · apply (sq_le_sq₀ ht0 hz).mp
      nlinarith [mul_nonneg (hθ i).le hz]
    · apply (sq_le_sq₀ hz (add_nonneg ht0 (hθ i).le)).mp
      have hsq : (z i-θ i)^2 ≤ (t*s i)^2 := by nlinarith [mul_le_mul_of_nonneg_left (hn i) (hθ i).le]
      have hd := (sq_le_sq₀ (sub_nonneg.mpr (hn i)) ht0).mp hsq
      nlinarith [mul_self_le_mul_self hz (by linarith : z i ≤ t*s i+θ i)]
  have ht1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hbox i).1)
  have ht2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hbox i).2)
  rw [← Finset.mul_sum,hs1,mul_one,hm] at ht1
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hs1,hθ1,mul_one,hm] at ht2
  intro i
  have ha := (hbox i).1
  have hb := (hbox i).2
  have hm' : t*s i ≤ m*s i := mul_le_mul_of_nonneg_right ht1 (hs i).le
  have hm'' : m*s i ≤ (t+1)*s i := mul_le_mul_of_nonneg_right ht2 (hs i).le
  constructor
  · apply (le_div_iff₀ hmp).mpr
    nlinarith [mul_le_mul_of_nonneg_right (show m/2 ≤ t by linarith) (hs i).le]
  · rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add,div_le_iff₀ hmp,add_mul,div_mul_cancel₀ _ hmp.ne']
      linarith [hs i]
    · rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ hmp]
      linarith [hθ i]

/-- An elementary logarithm estimate uniform over u ≥ s/2. -/
theorem log_diff {u s e : ℝ} (hs : 0 < s) (hu : s/2 ≤ u) (he : |u-s| ≤ e) :
    |log s-log u| ≤ 2*e/s := by
  have hp : 0 < u := by linarith
  have he0 := (abs_nonneg _).trans he
  have hb := abs_sub_le_iff.mp he
  have hsu := Real.log_le_sub_one_of_pos (div_pos hs hp)
  have hus := Real.log_le_sub_one_of_pos (div_pos hp hs)
  rw [Real.log_div hs.ne' hp.ne'] at hsu
  rw [Real.log_div hp.ne' hs.ne'] at hus
  rw [abs_sub_le_iff]
  constructor
  · apply hsu.trans
    rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul]
    have hx : e ≤ (2*e/s)*u := by
      calc
        e = (2*e/s)*(s/2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hu (div_nonneg (by linarith) hs.le)
    linarith
  · apply hus.trans
    rw [sub_le_iff_le_add,div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne',one_mul]
    linarith

/-- Absolute error constants for the angular divergence and dual factor.
They depend only on the fixed positive block fractions and masses. -/
noncomputable def logConstant (θ s : ι → ℝ) := ∑ i, θ i*(2*(θ i+s i)/s i)
noncomputable def squareConstant (θ s : ι → ℝ) := ∑ i, 2*(θ i+s i)^2/s i

theorem angular_errors {θ s u : ι → ℝ} {m : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i)
    (hsum : ∑ i, s i = 1) (husum : ∑ i, u i = 1) (hm : 0 < m)
    (hbox : ∀ i, s i/2 ≤ u i ∧ |u i-s i| ≤ (θ i+s i)/m) :
    |divergence θ u-divergence θ s| ≤ logConstant θ s/m ∧
    0 ≤ sqrt (dualSq s u)-1 ∧ sqrt (dualSq s u)-1 ≤ squareConstant θ s/m^2 := by
  have hu i : 0 < u i := (half_pos (hs i)).trans_le (hbox i).1
  constructor
  · unfold divergence logConstant
    rw [← Finset.sum_sub_distrib,Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [← mul_sub,abs_mul,abs_of_pos (hθ i),Real.log_div (hθ i).ne' (hu i).ne',Real.log_div (hθ i).ne' (hs i).ne']
    have he : log (θ i)-log (u i)-(log (θ i)-log (s i)) = log (s i)-log (u i) := by ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (log_diff (hs i) (hbox i).1 (hbox i).2) (hθ i).le
    convert hh using 1; ring
  · have hd := (simplex_dual_floor (s := s) hu hsum husum).1
    have hsqrt : 1 ≤ sqrt (dualSq s u) := by simpa using Real.sqrt_le_sqrt hd
    refine ⟨by linarith,?_⟩
    have hres := residual_identity s u (fun _ => 1) hu 1
    simp [gain,energy,hsum,husum] at hres
    have hsq := Real.sq_sqrt (zero_le_one.trans hd)
    have hh : ∑ i, (u i-s i)^2/u i ≤ squareConstant θ s/m^2 := by
      unfold squareConstant
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      apply (div_le_iff₀ (hu i)).mpr
      have hb := (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg _) (hbox i).2)).mpr (hbox i).2
      rw [sq_abs] at hb
      apply hb.trans
      calc
        ((θ i+s i)/m)^2 = (2*(θ i+s i)^2/s i/m^2)*(s i/2) := by field_simp [(hs i).ne',hm.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbox i).1 (div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hs i).le) (sq_nonneg _))
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (show 0 ≤ sqrt (dualSq s u) from sqrt_nonneg _)]

theorem radial_displacement {h m D D' L : ℝ} (hm : 2 ≤ m) (hmh : m ≤ h) (hh : h ≤ 3*m)
    (hL : 0 ≤ L) (he : |D'-D| ≤ L/m) (hr : h-m = D'+log (h/m)) :
    let K := |D|+L+2
    0 ≤ h-m ∧ h-m ≤ K ∧ |h-m-D| ≤ (L+K)/m := by
  let K := |D|+L+2
  have hmp : 0 < m := by linarith
  have hp : 0 < h/m := div_pos (hmp.trans_le hmh) hmp
  have hlo : 0 ≤ log (h/m) := Real.log_nonneg ((one_le_div hmp).mpr hmh)
  have hlu := Real.log_le_sub_one_of_pos hp
  have hln : log (h/m) ≤ 2 := by have := (div_le_iff₀ hmp).mpr hh; linarith
  have hK : h-m ≤ K := by
    have h1 := (le_abs_self (D'-D)).trans he
    have h2 : L/m ≤ L := (div_le_iff₀ hmp).mpr (by nlinarith [mul_le_mul_of_nonneg_left hm hL])
    dsimp [K]
    linarith [le_abs_self D]
  refine ⟨sub_nonneg.mpr hmh,hK,?_⟩
  have hx : log (h/m) ≤ K/m := by
    calc
      _ ≤ h/m-1 := hlu
      _ = (h-m)/m := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hK hmp.le
  have hid : h-m-D = (D'-D)+log (h/m) := by linarith
  rw [hid,add_div]
  exact (abs_add_le _ _).trans (add_le_add he (by simpa only [abs_of_nonneg hlo] using hx))

/-- Controlled second-order expansion of the square-root radial factor.
The exact rational remainder is quadratic in a-1 for a=sqrt(h/m). -/
theorem radial_factor {m h K : ℝ} (hmp : 0 < m) (hmh : m ≤ h) (hh : h ≤ 3*m) (hK : h-m ≤ K) :
    let a := sqrt (h/m)
    1 ≤ a ∧ a ≤ 2 ∧ |a-1-(h-m)/(2*h)| ≤ 3*K^2/m^2 := by
  let a := sqrt (h/m)
  have hp := hmp.trans_le hmh
  have ha : 1 ≤ a := by simpa [a] using sqrt_le_sqrt ((one_le_div hmp).mpr hmh)
  have hs : a^2 = h/m := Real.sq_sqrt (div_pos hp hmp).le
  have he : a^2*m=h := (eq_div_iff hmp.ne').mp hs
  have h2 : a ≤ 2 := by
    have h3 : a^2 ≤ 3 := hs.trans_le ((div_le_iff₀ hmp).mpr hh)
    nlinarith
  have hd : a-1 ≤ K/m := by
    apply (le_div_iff₀ hmp).mpr
    have hx : a ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0≤a)]
    nlinarith [mul_le_mul_of_nonneg_right hx hmp.le]
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr ha) ((sub_nonneg.mpr ha).trans hd)).mpr hd
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hid : a-1-(h-m)/(2*h) = (a-1)^2*((2*a+1)/(2*a^2)) := by
    rw [← he]; field_simp [ha0.ne',hmp.ne']; ring
  have hcoeff : (2*a+1)/(2*a^2) ≤ 3 := by
    apply (div_le_iff₀ (by positivity)).mpr; nlinarith [mul_self_le_mul_self zero_le_one ha]
  refine ⟨ha,h2,?_⟩
  change |a-1-(h-m)/(2*h)| ≤ _
  rw [hid,abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
  calc
    _ ≤ (K/m)^2*3 := mul_le_mul_of_nonneg hsq hcoeff (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem ratio_estimate {h m D D' L A C : ℝ} (hm : 2 ≤ m) (hmh : m ≤ h) (hh : h ≤ 3*m)
    (hL : 0 ≤ L) (he : |D'-D| ≤ L/m) (hr : h-m = D'+log (h/m))
    (ha : 0 ≤ A-1) (hA : A-1 ≤ C/m^2) :
    let K := |D|+L+2
    |sqrt (h/m)*A-1-D/(2*h)| ≤ 9*(3*K^2+2*C+L+K)/h^2 := by
  let K := |D|+L+2
  let a := sqrt (h/m)
  have hmp : 0 < m := by linarith
  have hp := hmp.trans_le hmh
  obtain ⟨_,hK,hd⟩ := radial_displacement hm hmh hh hL he hr
  obtain ⟨ha1,ha2,hrad⟩ := radial_factor hmp hmh hh hK
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hC0 : 0 ≤ C := by have := (le_div_iff₀ (sq_pos_of_pos hmp)).mp (ha.trans hA); linarith
  have hangle : |a*(A-1)| ≤ 2*C/m^2 := by
    rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) ha)]
    convert mul_le_mul_of_nonneg ha2 hA (sqrt_nonneg _) (ha.trans hA) using 1; ring
  have hdiff : |(h-m-D)/(2*h)| ≤ (L+K)/m^2 := by
    rw [abs_div,abs_of_pos (show 0 < 2*h by linarith)]
    apply (div_le_iff₀ (by linarith : 0 < 2*h)).mpr
    apply hd.trans
    have hid : (L+K)/m = (L+K)/m^2*m := by field_simp [hmp.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (add_nonneg hL hK0) (sq_nonneg _))
  have hid : a*A-1-D/(2*h) = (a-1-(h-m)/(2*h))+a*(A-1)+(h-m-D)/(2*h) := by ring
  change |a*A-1-D/(2*h)| ≤ _
  rw [hid]
  have htri := (abs_add_le ((a-1-(h-m)/(2*h))+a*(A-1)) ((h-m-D)/(2*h))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  apply htri.trans ((add_le_add (add_le_add hrad hangle) hdiff).trans _)
  change 3*K^2/m^2+2*C/m^2+(L+K)/m^2 ≤ _
  rw [← add_div,← add_div]
  have hh2 := (sq_le_sq₀ hp.le (by linarith : 0 ≤ 3*m)).mpr hh
  apply (div_le_div_iff₀ (sq_pos_of_pos hmp) (sq_pos_of_pos hp)).mpr
  have hn : 0 ≤ 3*K^2+2*C+(L+K) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh2 hn]

theorem height_bounds {h b : ℝ} (hh : 1 ≤ h) (hr : radialRate h = b) :
    2*b ≤ h ∧ h ≤ 4*b+2 := by
  have hp := zero_lt_one.trans_le hh
  have ha := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 2))
  rw [Real.log_div hp.ne' (by norm_num : (2:ℝ) ≠ 0)] at ha
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  unfold radialRate at hr
  constructor <;> linarith [Real.log_nonneg hh]

/-- Uniform remainder for the first expansion at any positive critical
point, with constants independent of b and of the finite-width regime. -/
theorem critical_estimate [Nonempty ι] {θ s : ι → ℝ} {b h α : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i) (hθ1 : ∑ i, θ i = 1) (hs1 : ∑ i, s i = 1)
    (hb : 1 ≤ b) (hh : 1 ≤ h) (hr : radialRate h = b) (hα : 0 < α)
    (he : gaussianRate θ (kktRoot θ s α) = b) :
    let D := divergence θ s
    let L := logConstant θ s
    let K := |D|+L+2
    |sqrt (dualSq s (kktRoot θ s α))/sqrt (1/h)-1-D/(2*h)| ≤
      9*(3*K^2+2*squareConstant θ s+L+K)/h^2 := by
  let z := kktRoot θ s α
  let m := ∑ i, z i
  let u := fun i => z i/m
  have hprop i := kktRoot_properties (s := s) hθ hα.le i
  have hzp i : 0 < z i := (hθ i).trans_le (hprop i).1
  have hsum : (∑ i, (z i-θ i-θ i*log (z i/θ i))) ≤ m := by
    apply Finset.sum_le_sum
    intro i _
    have hratio : 1 ≤ z i/θ i := (one_le_div (hθ i)).mpr (hprop i).1
    linarith [mul_nonneg (hθ i).le (Real.log_nonneg hratio),hθ i]
  have hbm : 2*b ≤ m := by change (∑ i, (z i-θ i-θ i*log (z i/θ i)))/2 = b at he; linarith
  have hm2 : 2 ≤ m := by linarith
  have hmp : 0 < m := by linarith
  have hp := zero_lt_one.trans_le hh
  have hmh : m ≤ h := (gaussian_max_energy hθ hθ1 hh).2
    ⟨z, ⟨hzp,he.trans_le hr.symm.le⟩,rfl⟩
  have hhm : h ≤ 3*m := by linarith [(height_bounds hh hr).2]
  have hbox := energy_localization hθ hs hθ1 hs1 (sqrt_nonneg α) (fun i => (hprop i).1)
    (fun i => by simpa only [Real.sq_sqrt hα.le] using (hprop i).2) (m := m) rfl hm2
  have hu1 : ∑ i, u i = 1 := by unfold u; rw [← Finset.sum_div]; exact div_self hmp.ne'
  have hup i : 0 < u i := div_pos (hzp i) hmp
  obtain ⟨hL,hA0,hA⟩ := angular_errors hθ hs hs1 hu1 hmp hbox
  have hz : (fun i => m*u i) = z := by funext i; unfold u; field_simp
  have hde := gaussian_rate_decomposition hθ hup hθ1 hu1 hmp
  rw [hz,show gaussianRate θ z = b from he] at hde
  have hd : h-m = divergence θ u+log (h/m) := by
    rw [Real.log_div hp.ne' hmp.ne']
    unfold radialRate angularRate at hde
    unfold radialRate at hr
    unfold divergence
    linarith
  have hL0 : 0 ≤ logConstant θ s := Finset.sum_nonneg (fun i _ => mul_nonneg (hθ i).le
    (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (hθ i).le (hs i).le)) (hs i).le))
  have hest := ratio_estimate hm2 hmh hhm hL0 hL hd hA0 hA
  have hF : dualSq s z = dualSq s u/m := by
    unfold dualSq; rw [Finset.sum_div]; apply Finset.sum_congr rfl
    intro i _
    have hzi : m*u i = z i := congrFun hz i
    rw [← hzi]; ring
  have hFpos : 0 ≤ dualSq s u := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hup i).le)
  have hratio : sqrt (dualSq s z)/sqrt (1/h) = sqrt (h/m)*sqrt (dualSq s u) := by
    rw [hF,Real.sqrt_div hFpos,Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_div hp.le]
    field_simp [(Real.sqrt_pos.mpr hp).ne',(Real.sqrt_pos.mpr hmp).ne']
  change |sqrt (dualSq s z)/sqrt (1/h)-1-_/(_*h)| ≤ _
  rw [hratio]; exact hest

/-- Second expansion after changing variables from radial height h to
the limiting exponential budget b. -/
theorem budget_remainder {D V C b h : ℝ} (hC : 0 ≤ C) (hb : 1 ≤ b) (hlb : 1 ≤ log b)
    (hh : 1 ≤ h) (hr : radialRate h = b) (he : |V-D/(2*h)| ≤ C/h^2) :
    |V-D/(4*b)| ≤ (C+|D| *(2+log 6))* (log b/b^2) := by
  have hp := zero_lt_one.trans_le hh
  have hbp := zero_lt_one.trans_le hb
  obtain ⟨hbh,hupper⟩ := height_bounds hh hr
  have hlog : log h ≤ log 6 + log b := by
    rw [← Real.log_mul (by norm_num : (6:ℝ) ≠ 0) hbp.ne']
    exact Real.log_le_log hp (by linarith)
  have hc : C/h^2 ≤ C*(log b/b^2) := by
    have hsq := (sq_le_sq₀ hbp.le hp.le).mpr (by linarith : b ≤ h)
    have h1 := div_le_div_of_nonneg_left hC (sq_pos_of_pos hbp) hsq
    have h2 := mul_le_mul_of_nonneg_right hlb (div_nonneg hC (sq_nonneg b))
    nlinarith only [h1,h2, mul_assoc C (log b) ((b^2)⁻¹),
      show log b*(C/b^2) = C*(log b/b^2) by ring]
  have hlog' : h-2*b ≤ (2+log 6)*log b := by
    unfold radialRate at hr
    nlinarith [mul_le_mul_of_nonneg_left hlb (show 0 ≤ 1+log 6 by positivity)]
  have hdiff : |D/(2*h)-D/(4*b)| ≤ |D| *(2+log 6)*(log b/b^2) := by
    have hid : D/(2*h)-D/(4*b) = -D*((h-2*b)/(4*b*h)) := by field_simp; ring
    rw [hid,abs_mul,abs_neg,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hbh) (by positivity))]
    rw [mul_assoc (|D|) (2+log 6) (log b/b^2)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (div_le_iff₀ (by positivity : 0 < 4*b*h)).mpr
    have hs : b^2 ≤ 4*b*h := by nlinarith [mul_le_mul_of_nonneg_left hbh hbp.le,sq_nonneg b]
    have hh' := mul_le_mul_of_nonneg_left hs (show 0 ≤ (2+log 6)*(log b/b^2) by positivity)
    have heq : ((2+log 6)*(log b/b^2))*b^2 = (2+log 6)*log b := by field_simp [hbp.ne']
    exact hlog'.trans (heq ▸ hh')
  exact (abs_sub_le V (D/(2*h)) (D/(4*b))).trans (by simpa only [add_mul] using add_le_add (he.trans hc) hdiff)

noncomputable def height (b : ℝ) : ℝ := (radial_root (le_max_left 0 b)).exists.choose

theorem height_spec {b : ℝ} (hb : 0 ≤ b) : 1 ≤ height b ∧ radialRate (height b) = b := by
  simpa only [height,max_eq_right hb] using (radial_root (le_max_left 0 b)).exists.choose_spec

variable [Nonempty ι]

noncomputable def parameter {θ s : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i) (b : ℝ) : ℝ :=
  if hb : 0 < b then (kkt_parameter_existsUnique hθ hs hb).exists.choose else 0

theorem parameter_spec {θ s : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i) {b : ℝ} (hb : 0 < b) :
    0 < parameter hθ hs b ∧ gaussianRate θ (kktRoot θ s (parameter hθ hs b)) = b := by
  simpa only [parameter,dite_eq_left hb] using (kkt_parameter_existsUnique hθ hs hb).exists.choose_spec

/-- The deterministic gains reached in the first (width) limit. -/
noncomputable def free {θ s : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i) (b : ℝ) :=
  sqrt (dualSq s (kktRoot θ s (parameter hθ hs b)))
noncomputable def polar (b : ℝ) := sqrt (1/height b)

/-- At each fixed finite b, these two functions are the limits of the actual
finite-width Gaussian block objectives. -/
theorem fixed_budget_limits (P : GaussianOptimum.Regime ι) (hθ : ∑ i, P.theta i = 1) :
    Tendsto (GaussianOptimum.optimum P univ) atTop (𝓝 (free P.fractions_pos P.masses_pos P.b)) ∧
    Tendsto (GaussianOptimum.optimum P GaussianOptimum.common) atTop (𝓝 (polar P.b)) := by
  obtain ⟨h,u,H⟩ := gaussian_block_phase P hθ
  have hh := height_spec P.rate_nonneg
  have hh' := H.radial_unique _ hh.1 hh.2
  have hu : u = kktRoot P.theta P.s (parameter P.fractions_pos P.masses_pos P.b) := by
    rcases P.rate_nonneg.eq_or_lt with he | hb
    · rw [show parameter P.fractions_pos P.masses_pos P.b = 0 by simp [parameter,he.symm],
        kktRoot_zero P.fractions_pos]
      exact H.zero_budget he.symm
    · obtain ⟨a,⟨ha,he,haz⟩,_⟩ := H.positive_budget hb
      have hc := parameter_spec P.fractions_pos P.masses_pos hb
      have hau := (kkt_parameter_existsUnique P.fractions_pos P.masses_pos hb).unique
        ⟨ha,haz ▸ he⟩ hc
      simpa only [← hau] using haz
  exact ⟨by simpa only [free,← hu] using H.free_limit,by simpa only [polar,hh'] using H.polar_limit⟩

/-- H.2. The asymptotic variable here is the real limiting budget b.
The preceding theorem handles widths tending to infinity with b fixed. -/
theorem large_budget_relative_gap {θ s : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hs : ∀ i, 0 < s i)
    (hθ1 : ∑ i, θ i = 1) (hs1 : ∑ i, s i = 1) :
    let D := divergence θ s
    let gap := fun b => free hθ hs b/polar b-1
    ((fun b => gap b-D/(2*height b)) =O[atTop] (fun b => 1/(height b)^2)) ∧
    ((fun b => gap b-D/(4*b)) =O[atTop] (fun b => log b/b^2)) := by
  let D := divergence θ s
  let L := logConstant θ s
  let K := |D|+L+2
  let C := 9*(3*K^2+2*squareConstant θ s+L+K)
  let gap := fun b => free hθ hs b/polar b-1
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => mul_nonneg (hθ i).le
    (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (hθ i).le (hs i).le)) (hs i).le))
  have hS : 0 ≤ squareConstant θ s := Finset.sum_nonneg (fun i _ =>
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hs i).le)
  have hC : 0 ≤ C := by dsimp only [C,K]; positivity
  have he {b : ℝ} (hb : 1 ≤ b) : |gap b-D/(2*height b)| ≤ C/(height b)^2 := by
    have hpos := zero_lt_one.trans_le hb
    have hh := height_spec hpos.le
    have ha := parameter_spec hθ hs hpos
    exact critical_estimate hθ hs hθ1 hs1 hb hh.1 hh.2 ha.1 ha.2
  constructor
  · apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    simp only [Real.norm_eq_abs,abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg (height b)))]
    convert he hb using 1; ring
  · apply IsBigO.of_bound (C+|D| *(2+log 6))
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (exp 1)] with b hb hbe
    have hbp := zero_lt_one.trans_le hb
    have hl := (Real.le_log_iff_exp_le hbp).mpr hbe
    have hh := height_spec hbp.le
    have h := budget_remainder hC hb hl hh.1 hh.2 (he hb)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (zero_le_one.trans hl) (sq_nonneg b))] using h

end MuonOutlier.LargeBudget
