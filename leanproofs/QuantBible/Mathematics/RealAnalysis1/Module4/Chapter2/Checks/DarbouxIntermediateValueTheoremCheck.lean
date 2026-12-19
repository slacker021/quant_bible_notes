import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.DarbouxIntermediateValueTheorem
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.DarbouxIntermediateValueTheorem
# Markdown Proof: [[Proof of the Darboux Intermediate-Value Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `ContinuousOn f I` and exhibits the step function
-- `f(x) = 0` for `x ≤ 1` and `f(x) = 2` for `x > 1` on `[0, 2]` with `γ = 1`.
/--
Demonstrates that removing the continuity premise allows a function on an interval with
endpoints `a < b` and `f a ≠ f b` to omit an intermediate value `γ` strictly between `f a`
and `f b`.
-/
lemma darboux_intermediate_value_theorem_sensitivity_counterexample :
    ∃ (I : Set ℝ) (f : ℝ → ℝ) (a b γ : ℝ),
      Set.OrdConnected I ∧
      a ∈ I ∧
      b ∈ I ∧
      a < b ∧
      f a ≠ f b ∧
      ((f a < γ ∧ γ < f b) ∨ (f b < γ ∧ γ < f a)) ∧
      ¬ ContinuousOn f I ∧
      ¬ (∃ c ∈ Set.Ioo a b, f c = γ) := by
  classical
  let I : Set ℝ := Set.Icc 0 2
  let f : ℝ → ℝ := fun x => if x ≤ 1 then 0 else 2
  have h_no_val : ¬ (∃ c ∈ Set.Ioo (0 : ℝ) 2, f c = 1) := by
    rintro ⟨c, _, h_eq⟩
    dsimp only [f] at h_eq
    split_ifs at h_eq <;> norm_num at h_eq
  refine ⟨I, f, 0, 2, 1, Set.ordConnected_Icc,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num [f], Or.inl ⟨by norm_num [f], by norm_num [f]⟩, ?_, h_no_val⟩
  intro h_cont
  exact h_no_val
    (darboux_intermediate_value_theorem I Set.ordConnected_Icc f h_cont 0 2
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num [f]) 1 (Or.inl ⟨by norm_num [f], by norm_num [f]⟩))

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (I : Set ℝ)
    (h_interval : Set.OrdConnected I)
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f I)
    (a b : ℝ)
    (ha : a ∈ I)
    (hb : b ∈ I)
    (h_order : a < b)
    (h_ne : f a ≠ f b)
    (γ : ℝ)
    (h_between : (f a < γ ∧ γ < f b) ∨ (f b < γ ∧ γ < f a)) : True := by
  have _ := And.intro h_interval (And.intro h_cont (And.intro ha (And.intro hb
    (And.intro h_order (And.intro h_ne h_between)))))
  fail_if_success
    (have _ : ¬ (∃ c ∈ Set.Ioo a b, f c = γ) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ c ∈ Set.Ioo a b, f c = γ) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.darboux_intermediate_value_theorem_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms darboux_intermediate_value_theorem_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
