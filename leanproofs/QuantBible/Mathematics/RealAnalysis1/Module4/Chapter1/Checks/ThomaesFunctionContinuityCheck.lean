import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.ThomaesFunctionContinuity

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.ThomaesFunctionContinuity
# Markdown Proof: [[Proof that Thomae's Function is Dense-Irrational Continuous]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples
/--
Demonstrates that dropping the irrationality hypothesis from `thomae_continuous_at_irrational`
admits the concrete point `a = 1 / 2 ∈ (0, 1)` at which `thomae` is not continuous.
-/
lemma thomae_continuous_sensitivity_drop_irrational :
    ∃ a : ℝ,
      a ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ (∀ ε > 0, ∃ δ > 0,
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, |x - a| < δ → |thomae x - thomae a| < ε) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  exact thomae_discontinuous_at_rational (1 / 2) (by norm_num) ⟨1 / 2, by norm_num⟩

/--
Demonstrates that dropping the rationality hypothesis from `thomae_discontinuous_at_rational`
admits the concrete point `a = √2 / 2 ∈ (0, 1)` at which `thomae` is continuous.
-/
lemma thomae_discontinuous_sensitivity_drop_rational :
    ∃ a : ℝ,
      a ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ ε > 0, ∃ δ > 0,
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, |x - a| < δ → |thomae x - thomae a| < ε) := by
  have h_sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_sqrt2_lt_two : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h_mem : Real.sqrt 2 / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_irr : Irrational (Real.sqrt 2 / 2) :=
    irrational_sqrt_two.div_natCast (by norm_num : (2 : ℕ) ≠ 0)
  exact ⟨Real.sqrt 2 / 2, h_mem, thomae_continuous_at_irrational (Real.sqrt 2 / 2) h_mem h_irr⟩

-- Audit 2: Lightweight Poison-Pill Smoke Tests
example
    (a : ℝ)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hrat : ∃ q : ℚ, (q : ℝ) = a) : True := by
  have _ : a ∈ Set.Ioo (0 : ℝ) 1 ∧ (∃ q : ℚ, (q : ℝ) = a) := ⟨ha, hrat⟩
  fail_if_success
    (have _ : ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |x - a| < δ → |thomae x - thomae a| < ε := by aesop)
  fail_if_success
    (have _ : ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |x - a| < δ → |thomae x - thomae a| < ε := by linarith)
  trivial

example
    (a : ℝ)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational a) : True := by
  have _ : a ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational a := ⟨ha, hirr⟩
  fail_if_success
    (have _ : ¬ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |x - a| < δ → |thomae x - thomae a| < ε) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |x - a| < δ → |thomae x - thomae a| < ε) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for Counterexamples
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.thomae_continuous_sensitivity_drop_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thomae_continuous_sensitivity_drop_irrational

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.thomae_discontinuous_sensitivity_drop_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thomae_discontinuous_sensitivity_drop_rational

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
