import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.PolynomialReconstructionFromJet

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.PolynomialReconstructionFromJet
# Markdown Proof: [[Proof of Polynomial Reconstruction from Jet Coordinates]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the degree bound `P.natDegree ≤ n` for `n = 1`, `x₀ = 0`, `α = fun _ => 0`:
-- both `0` and `X ^ 2` satisfy `iteratedDeriv k P.eval 0 = 0` for all `k ≤ 1`,
-- yet `0 ≠ X ^ 2`.
/--
Demonstrates that removing the degree bound `P.natDegree ≤ n` breaks uniqueness:
for `n = 1`, `x₀ = 0`, and zero jet coordinates, both `0` and `X ^ 2` match the jet.
-/
lemma polynomial_reconstruction_sensitivity_counterexample :
    ∃ (P Q : Polynomial ℝ),
      P ≠ Q ∧
      (∀ k ≤ 1, iteratedDeriv k (fun x : ℝ => P.eval x) 0 = 0) ∧
      (∀ k ≤ 1, iteratedDeriv k (fun x : ℝ => Q.eval x) 0 = 0) := by
  refine ⟨0, Polynomial.X ^ 2, ?_, ?_, ?_⟩
  · intro h
    have := congr_arg (fun p : Polynomial ℝ => p.eval 1) h
    norm_num at this
  · intro k _
    simp
  · intro k hk
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 => omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (n : ℕ) (x₀ : ℝ) (α : ℕ → ℝ) : True := by
  have _ := (n, x₀, α)
  fail_if_success
    (have _ : ¬ (∃! P : Polynomial ℝ,
      P.natDegree ≤ n ∧
      ∀ k ≤ n, iteratedDeriv k (fun x : ℝ => P.eval x) x₀ = α k) := by tauto)
  fail_if_success
    (have _ : ¬ (∃! P : Polynomial ℝ,
      P.natDegree ≤ n ∧
      ∀ k ≤ n, iteratedDeriv k (fun x : ℝ => P.eval x) x₀ = α k) := by omega)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.polynomial_reconstruction_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_reconstruction_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
