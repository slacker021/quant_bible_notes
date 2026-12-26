import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.GeometricClassificationR2R3

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module2.Chapter3.GeometricClassificationR2R3
# Markdown Proof: [[Proof of Geometric Classification of Subspaces of R2 and R3]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `a ≠ 0 ∨ b ≠ 0` in `proposition_1_line_from_eq`: taking `a = 0` and
-- `b = 0` gives the entire plane `ℝ²`, which cannot be spanned by a single vector.
/--
Demonstrates that removing the nonzero-coefficient hypothesis from
`proposition_1_line_from_eq` admits a degenerate equation whose solution set
is not a line through the origin.
-/
lemma proposition_1_line_from_eq_sensitivity_counterexample :
    ∃ a b : ℝ,
      ¬ (∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        ∀ p : Fin 2 → ℝ, p ∈ Submodule.span ℝ {v} ↔ a * p 0 + b * p 1 = 0) := by
  refine ⟨0, 0, ?_⟩
  rintro ⟨v, _, hv⟩
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ Submodule.span ℝ {v} := (hv ![1, 0]).mpr (by norm_num)
  have h2 : (![0, 1] : Fin 2 → ℝ) ∈ Submodule.span ℝ {v} := (hv ![0, 1]).mpr (by norm_num)
  rw [Submodule.mem_span_singleton] at h1 h2
  rcases h1 with ⟨t₁, ht₁⟩
  rcases h2 with ⟨t₂, ht₂⟩
  have h10 : t₁ * v 0 = 1 := by simpa using congrFun ht₁ 0
  have h11 : t₁ * v 1 = 0 := by simpa using congrFun ht₁ 1
  have h20 : t₂ * v 0 = 0 := by simpa using congrFun ht₂ 0
  have h21 : t₂ * v 1 = 1 := by simpa using congrFun ht₂ 1
  nlinarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (U : Submodule ℝ (Fin 2 → ℝ)) : True := by
  have _ := U
  fail_if_success
    (have _ : ¬ (U = ⊥ ∨ (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ U = Submodule.span ℝ {v}) ∨ U = ⊤) := by
      aesop)
  fail_if_success
    (have _ : ¬ (U = ⊥ ∨ (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ U = Submodule.span ℝ {v}) ∨ U = ⊤) := by
      linarith)
  trivial

example (U : Submodule ℝ (Fin 3 → ℝ)) : True := by
  have _ := U
  fail_if_success
    (have _ :
      ¬ (U = ⊥ ∨
        (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ U = Submodule.span ℝ {v}) ∨
        (∃ u w : Fin 3 → ℝ, LinearIndependent ℝ ![u, w] ∧ U = Submodule.span ℝ {u, w}) ∨
        U = ⊤) := by aesop)
  fail_if_success
    (have _ :
      ¬ (U = ⊥ ∨
        (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ U = Submodule.span ℝ {v}) ∨
        (∃ u w : Fin 3 → ℝ, LinearIndependent ℝ ![u, w] ∧ U = Submodule.span ℝ {u, w}) ∨
        U = ⊤) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.Checks.proposition_1_line_from_eq_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_line_from_eq_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module2.Chapter3.Checks
