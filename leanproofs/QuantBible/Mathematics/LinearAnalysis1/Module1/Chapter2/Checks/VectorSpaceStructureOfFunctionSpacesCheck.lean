import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.VectorSpaceStructureOfFunctionSpaces

/-!
# Verification Checks: Vector Space Structure of Function Spaces

Axiom audits, non-vacuity checks, and hypothesis-sensitivity smoke tests for
`VectorSpaceStructureOfFunctionSpaces.lean`.
-/

namespace QuantBible.LinearAnalysis1.Module1.Chapter2.Checks

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.vectorSpaceStructureOfFunctionSpaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.vectorSpaceStructureOfFunctionSpaces

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_nontrivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_nontrivial

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_comm' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_comm

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_assoc' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_assoc

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_mul_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_mul_smul

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_zero

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_neg_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_neg_cancel

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_one_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_one_smul

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_smul_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_smul_add

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_add_smul

-- Non-vacuity witness check for `ℕ → ℝ` and `ℕ → ℂ`.
example : ∃ f : ℕ → ℝ, f ≠ 0 :=
  QuantBible.LinearAnalysis1.Module1.Chapter2.witness_real_sequence_space_nontrivial

example : ∃ f : ℕ → ℂ, f ≠ 0 :=
  QuantBible.LinearAnalysis1.Module1.Chapter2.witness_complex_sequence_space_nontrivial

-- Hypothesis-sensitivity check: when `S` is empty (`Empty`), `S → V` is a subsingleton
-- (cannot have a nonzero function distinct from `0`).
example : ¬ ∃ f : Empty → ℝ, f ≠ 0 := by
  rintro ⟨f, hf⟩
  apply hf
  funext x
  exact x.elim

-- Smoke test: `function_space_nontrivial` fails when `S = Empty`.
example : True := by
  fail_if_success
    have _ : ∃ f : Empty → ℝ, f ≠ 0 :=
      QuantBible.LinearAnalysis1.Module1.Chapter2.function_space_nontrivial
  trivial

end QuantBible.LinearAnalysis1.Module1.Chapter2.Checks
