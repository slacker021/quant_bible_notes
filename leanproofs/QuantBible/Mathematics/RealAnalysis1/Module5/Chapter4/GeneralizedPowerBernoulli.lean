-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - L'Hôpital's Rule and Applications
# Target: Generalized Power-Bernoulli Differential Inequality (Propositions 1–2)
# Markdown Proof: [[Proof of the Generalized Power-Bernoulli Differential Inequality]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `α : ℝ` with `0 < α ∧ α < 1` (Proposition 1) or `α < 0 ∨ 1 < α` (Proposition 2),
  `x : ℝ` with `0 < x` and `x ≠ 1`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 3: Auxiliary Definitions & Lemmas
/-- Auxiliary function `φ(x) := x^α - α x + α - 1` on `(0, ∞)`. -/
noncomputable def powerBernoulliPhi (α x : ℝ) : ℝ :=
  x ^ α - α * x + α - 1

/-- Value of `φ` at `x = 1`: `φ(1) = 0`. -/
lemma powerBernoulliPhi_one (α : ℝ) : powerBernoulliPhi α 1 = 0 := by
  unfold powerBernoulliPhi
  rw [Real.one_rpow]
  ring

/-- Derivative of `φ` at any `x > 0`: `φ'(x) = α (x^(α - 1) - 1)`. -/
lemma hasDerivAt_powerBernoulliPhi (α x : ℝ) (hx : 0 < x) :
    HasDerivAt (powerBernoulliPhi α) (α * (x ^ (α - 1) - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun y : ℝ => α * y) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have h3 : HasDerivAt (fun _ : ℝ => α - 1) 0 x := hasDerivAt_const x (α - 1)
  have h := (h1.sub h2).add h3
  convert h using 1
  · ext y; simp [powerBernoulliPhi]; ring
  · ring

/-- `φ` is continuous on `(0, ∞)`. -/
lemma continuousOn_powerBernoulliPhi (α : ℝ) :
    ContinuousOn (powerBernoulliPhi α) (Set.Ioi 0) :=
  fun x hx => (hasDerivAt_powerBernoulliPhi α x hx).continuousAt.continuousWithinAt

/-- Derivative value of `φ` at `x = 1`: `φ'(1) = 0`. -/
lemma deriv_powerBernoulliPhi_one (α : ℝ) : deriv (powerBernoulliPhi α) 1 = 0 := by
  have hd := (hasDerivAt_powerBernoulliPhi α 1 zero_lt_one).deriv
  rw [hd, Real.one_rpow]
  ring

-- Zone 4: Helper Monotonicity Lemmas
private lemma powerBernoulli_deriv_sign_pos_on_Ioo
    (α : ℝ) (h0 : 0 < α) (h1 : α < 1) {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    0 < deriv (powerBernoulliPhi α) y := by
  rw [(hasDerivAt_powerBernoulliPhi α y hy.1).deriv]
  have hpow : 1 < y ^ (α - 1) := by
    have := Real.rpow_lt_rpow_of_neg hy.1 hy.2 (sub_neg.mpr h1)
    rwa [Real.one_rpow] at this
  exact mul_pos h0 (sub_pos.mpr hpow)

private lemma powerBernoulli_deriv_sign_neg_on_Ioi
    (α : ℝ) (h0 : 0 < α) (h1 : α < 1) {y : ℝ} (hy : y ∈ Set.Ioi 1) :
    deriv (powerBernoulliPhi α) y < 0 := by
  have hy_pos : 0 < y := zero_lt_one.trans hy
  rw [(hasDerivAt_powerBernoulliPhi α y hy_pos).deriv]
  have hpow : y ^ (α - 1) < 1 := by
    have := Real.rpow_lt_rpow_of_neg zero_lt_one hy (sub_neg.mpr h1)
    rwa [Real.one_rpow] at this
  exact mul_neg_of_pos_of_neg h0 (sub_neg.mpr hpow)

private lemma powerBernoulli_deriv_sign_neg_on_Ioo
    (α : ℝ) (hα : α < 0 ∨ 1 < α) {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    deriv (powerBernoulliPhi α) y < 0 := by
  rw [(hasDerivAt_powerBernoulliPhi α y hy.1).deriv]
  rcases hα with hneg | hgt
  · have hpow : 1 < y ^ (α - 1) := by
      have := Real.rpow_lt_rpow_of_neg hy.1 hy.2 (show α - 1 < 0 by linarith)
      rwa [Real.one_rpow] at this
    exact mul_neg_of_neg_of_pos hneg (sub_pos.mpr hpow)
  · have hpow : y ^ (α - 1) < 1 := by
      have := Real.rpow_lt_rpow hy.1.le hy.2 (sub_pos.mpr hgt)
      rwa [Real.one_rpow] at this
    exact mul_neg_of_pos_of_neg (zero_lt_one.trans hgt) (sub_neg.mpr hpow)

private lemma powerBernoulli_deriv_sign_pos_on_Ioi
    (α : ℝ) (hα : α < 0 ∨ 1 < α) {y : ℝ} (hy : y ∈ Set.Ioi 1) :
    0 < deriv (powerBernoulliPhi α) y := by
  have hy_pos : 0 < y := zero_lt_one.trans hy
  rw [(hasDerivAt_powerBernoulliPhi α y hy_pos).deriv]
  rcases hα with hneg | hgt
  · have hpow : y ^ (α - 1) < 1 := by
      have := Real.rpow_lt_rpow_of_neg zero_lt_one hy (show α - 1 < 0 by linarith)
      rwa [Real.one_rpow] at this
    exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr hpow)
  · have hpow : 1 < y ^ (α - 1) := by
      have := Real.rpow_lt_rpow zero_le_one hy (sub_pos.mpr hgt)
      rwa [Real.one_rpow] at this
    exact mul_pos (zero_lt_one.trans hgt) (sub_pos.mpr hpow)

-- Zone 5: Primary Target Theorems
/--
Proposition 1 (Generalized Power-Bernoulli Differential Inequality, `0 < α < 1`):
For all `α ∈ (0, 1)` and all `x ∈ (0, ∞) \ {1}`,
`x^α - α x + α - 1 < 0`.
-/
theorem generalized_power_bernoulli_lt
    (α x : ℝ) (h0 : 0 < α) (h1 : α < 1) (hx : 0 < x) (hx1 : x ≠ 1) :
    x ^ α - α * x + α - 1 < 0 := by
  change powerBernoulliPhi α x < 0
  rw [← powerBernoulliPhi_one α]
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · have hmono : StrictMonoOn (powerBernoulliPhi α) (Set.Ioc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
        ((continuousOn_powerBernoulliPhi α).mono (fun _ hy => hy.1))
        (fun y hy => by
          rw [interior_Ioc] at hy
          exact powerBernoulli_deriv_sign_pos_on_Ioo α h0 h1 hy)
    exact hmono ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (powerBernoulliPhi α) (Set.Ici 1) :=
      strictAntiOn_of_deriv_neg (convex_Ici 1)
        ((continuousOn_powerBernoulliPhi α).mono (fun y (hy : 1 ≤ y) => zero_lt_one.trans_le hy))
        (fun y hy => by
          rw [interior_Ici] at hy
          exact powerBernoulli_deriv_sign_neg_on_Ioi α h0 h1 hy)
    exact hanti (by simp) hgt.le hgt

/--
Proposition 2 (Generalized Power-Bernoulli Differential Inequality, `α < 0` or `α > 1`):
For all `α ∈ (-∞, 0) ∪ (1, ∞)` and all `x ∈ (0, ∞) \ {1}`,
`x^α - α x + α - 1 > 0`.
-/
theorem generalized_power_bernoulli_gt
    (α x : ℝ) (hα : α < 0 ∨ 1 < α) (hx : 0 < x) (hx1 : x ≠ 1) :
    0 < x ^ α - α * x + α - 1 := by
  change 0 < powerBernoulliPhi α x
  rw [← powerBernoulliPhi_one α]
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · have hanti : StrictAntiOn (powerBernoulliPhi α) (Set.Ioc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
        ((continuousOn_powerBernoulliPhi α).mono (fun _ hy => hy.1))
        (fun y hy => by
          rw [interior_Ioc] at hy
          exact powerBernoulli_deriv_sign_neg_on_Ioo α hα hy)
    exact hanti ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · have hmono : StrictMonoOn (powerBernoulliPhi α) (Set.Ici 1) :=
      strictMonoOn_of_deriv_pos (convex_Ici 1)
        ((continuousOn_powerBernoulliPhi α).mono (fun y (hy : 1 ≤ y) => zero_lt_one.trans_le hy))
        (fun y hy => by
          rw [interior_Ici] at hy
          exact powerBernoulli_deriv_sign_pos_on_Ioi α hα hy)
    exact hmono (by simp) hgt.le hgt

-- Zone 6: Non-Vacuity Witnesses
/-- Witness for Proposition 1: `α = 1/2, x = 4`. -/
lemma generalized_power_bernoulli_lt_witness :
    ∃ α x : ℝ, 0 < α ∧ α < 1 ∧ 0 < x ∧ x ≠ 1 ∧ x ^ α - α * x + α - 1 < 0 :=
  ⟨1 / 2, 4, by norm_num, by norm_num, by norm_num, by norm_num,
    generalized_power_bernoulli_lt (1 / 2) 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Witness for Proposition 2: `α = 2, x = 2`. -/
lemma generalized_power_bernoulli_gt_witness :
    ∃ α x : ℝ, (α < 0 ∨ 1 < α) ∧ 0 < x ∧ x ≠ 1 ∧ 0 < x ^ α - α * x + α - 1 :=
  ⟨2, 2, Or.inr (by norm_num), by norm_num, by norm_num,
    generalized_power_bernoulli_gt 2 2 (Or.inr (by norm_num)) (by norm_num) (by norm_num)⟩

-- Zone 7: Sensitivity Counterexample (Boundary Necessity)
/-- Counterexample showing `x ≠ 1` cannot be dropped in Proposition 1. -/
lemma generalized_power_bernoulli_lt_counterexample_at_one :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ¬ ((1 : ℝ) ^ α - α * 1 + α - 1 < 0) := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  rw [Real.one_rpow]
  norm_num

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
