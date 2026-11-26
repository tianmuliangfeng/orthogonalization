import MuonOutlier.SpectralMatrixLimit
import MuonOutlier.LargeBudget
namespace MuonOutlier.SpectralMatrixLimit
open Set Filter Real Asymptotics MeasureTheory ProbabilityTheory SpectralSequence MatrixBlockObjective BlockDual
open scoped Topology
noncomputable section
variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]

theorem pair_of_sum {z : Fin 2 → ℝ} (h : ∑ i, z i = 1) : TwoBlock.pair (z 0) = z := by
  rw [Fin.sum_univ_two] at h
  funext i
  fin_cases i
  · rfl
  · change 1-z 0 = z 1
    linarith

/-- E.2, including the limit of the unrestricted finite-width matrix gains. -/
theorem two_block_matrix_limit (D : Data (Fin 2)) (B : Budget)
    (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) (hsep : D.theta 0 < D.mass 0) :
    ∃ tb ∈ Ico (D.theta 0) 1, TwoBlock.rate (D.theta 0) tb = B.b ∧
      (∀ w ∈ Ico (D.theta 0) 1, TwoBlock.rate (D.theta 0) w = B.b → w = tb) ∧
      let s := D.mass 0
      let t := min tb s
      let v := sqrt (s^2/t+(1-s)^2/(1-t))
      FiniteLimit (fun n => free (ambientSphere n) 1 (B.slope n) (D.layout n) (P n)) v ∧
        angValue D.theta D.mass B.b = v ∧
        (∀ y, Feasible (angularSet D.theta B.b) y → gain D.mass y = v → y 0/y 1 = s*(1-t)/(t*(1-s))) := by
  have hθ := pair_of_sum (sum_theta D)
  have hs := pair_of_sum (sum_mass D)
  have hslt : D.mass 0 < 1 := by
    have h := sum_mass D
    rw [Fin.sum_univ_two] at h
    linarith [D.mass_pos 1]
  obtain ⟨tb,ht,he,hu,hm,hr⟩ := TwoBlock.binary_optimum (D.theta_pos 0) hsep hslt B.nonneg
  rw [hθ,hs] at hm hr
  have hv := hm.csSup_eq
  obtain ⟨hfree,_,_⟩ := sphere_matrix_limit D B P hP
  exact ⟨tb,ht,he,hu,hv ▸ hfree,hv,hr⟩

variable {J : Type*} [Fintype J] [Nonempty J]

/-- H.2. First take the actual matrix limits at every finite budget rate.
The two remainder estimates then concern these same limiting gain functions. -/
theorem matrix_large_budget_gap (D : Data J) (P : ∀ n, Fin n → F n) (hP : ∀ n, Orthonormal ℝ (P n)) :
    let V := LargeBudget.free D.theta_pos D.mass_pos
    let W := LargeBudget.polar
    let H := LargeBudget.height
    let K := LargeBudget.divergence D.theta D.mass
    (∀ B : Budget,
      FiniteLimit (fun n => free (stdGaussian (Input (Fin n))) (1/sqrt n) (B.slope n) (D.layout n) (P n)) (V B.b) ∧
      FiniteLimit (fun n => polar (stdGaussian (Input (Fin n))) (1/sqrt n) (B.slope n) (D.layout n) (P n)) (W B.b)) ∧
    ((fun b => V b/W b - 1 - K/(2*H b)) =O[atTop] (fun b => 1/(H b)^2)) ∧
    ((fun b => V b/W b - 1 - K/(4*b)) =O[atTop] (fun b => log b/b^2)) := by
  refine ⟨?_, LargeBudget.large_budget_relative_gap D.theta_pos D.mass_pos (sum_theta D) (sum_mass D)⟩
  intro B
  obtain ⟨hf,hp⟩ := LargeBudget.fixed_budget_limits (gauss D B) (sum_theta D)
  have he := eventual_gaussian_values D B P hP
  exact ⟨finiteLimit_of_eventual_coe (he.mono (fun _ h => h.1)) hf,
    finiteLimit_of_eventual_coe (he.mono (fun _ h => h.2)) hp⟩
end
end MuonOutlier.SpectralMatrixLimit
