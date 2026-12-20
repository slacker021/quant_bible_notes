import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.UniquenessOfAsymptoticPolynomials

/-!
# Audit File for: Module5.Chapter3.UniquenessOfAsymptoticPolynomials
# Markdown Proof: [[Proof of the Uniqueness of Asymptotic Polynomials]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the accumulation point premise `AccPt x₀ (Filter.principal E)`:
-- take `E = {0}` and `x₀ = 0`. Then `E \ {x₀} = ∅`, so `nhdsWithin x₀ (E \ {x₀}) = ⊥`,
-- every `isLittleO` condition holds vacuously, yet `c 0 = 0 ≠ 1 = d 0`.
/--
Demonstrates that dropping the accumulation point premise allows the conclusion of
`uniqueness_of_asymptotic_polynomials` to fail for `E = {0}` and `x₀ = 0`.
-/
lemma uniqueness_of_asymptotic_polynomials_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (E : Set ℝ) (x₀ : ℝ) (n : ℕ) (c d : ℕ → ℝ),
      ((fun x => f x - asympPoly c n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
        (fun x => (x - x₀) ^ n)) ∧
      ((fun x => f x - asympPoly d n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
        (fun x => (x - x₀) ^ n)) ∧
      ¬ (∀ k ≤ n, c k = d k) := by
  let c : ℕ → ℝ := fun _ => 0
  let d : ℕ → ℝ := fun _ => 1
  refine ⟨fun _ => 0, {0}, 0, 0, c, d, ?_, ?_, ?_⟩
  · simp [nhdsWithin_empty]
  · simp [nhdsWithin_empty]
  · intro h
    have h0 := h 0 (Nat.le_refl 0)
    simp [c, d] at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ) (E : Set ℝ) (x₀ : ℝ) (n : ℕ) (c d : ℕ → ℝ)
    (hacc : AccPt x₀ (Filter.principal E))
    (hc : (fun x => f x - asympPoly c n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
      (fun x => (x - x₀) ^ n))
    (hd : (fun x => f x - asympPoly d n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
      (fun x => (x - x₀) ^ n)) : True := by
  have _ := And.intro hacc (And.intro hc hd)
  fail_if_success
    (have _ : ¬ (∀ k ≤ n, c k = d k) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ k ≤ n, c k = d k) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.uniqueness_of_asymptotic_polynomials_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_asymptotic_polynomials_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
