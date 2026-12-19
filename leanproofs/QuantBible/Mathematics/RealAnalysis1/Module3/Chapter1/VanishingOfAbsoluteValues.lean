-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.InequalitiesInvolvingLimits
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ArithmeticPropertiesOfLimits
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Corollary: Vanishing of Absolute Values
# Markdown Proof: [[Proof of the Corollary for the Squeeze Theorem of Limits]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorems

section VanishingOfAbsoluteValues

/--
Corollary (Vanishing of Absolute Values): A real sequence `x_n` satisfies
`lim |x_n| = 0` if and only if `lim x_n = 0`.
-/
theorem vanishing_of_absolute_values
    (x : ℕ → ℝ) :
    ConvergesTo (fun n => |x n|) 0 ↔ ConvergesTo x 0 := by
  constructor
  · intro h_abs
    have h_bound : ∀ n : ℕ, 0 < n → -|x n| ≤ x n ∧ x n ≤ |x n| :=
      fun n _ => ⟨neg_abs_le (x n), le_abs_self (x n)⟩
    have h_lower : ConvergesTo (fun n => -|x n|) 0 := by
      have h_mul := part4_scalar_mul_converges (fun n => |x n|) 0 (-1) h_abs
      simpa using h_mul
    exact squeeze_theorem (fun n => -|x n|) x (fun n => |x n|) 0 0 h_bound h_lower h_abs
  · intro h_x ε hε
    rcases h_x ε hε with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    simpa [abs_abs] using hN n hn

end VanishingOfAbsoluteValues

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `vanishing_of_absolute_values` is non-vacuously instantiated by
the constant zero sequence `x_n = 0`.
-/
lemma vanishing_of_absolute_values_witness :
    ∃ x : ℕ → ℝ, ConvergesTo (fun n => |x n|) 0 ∧ ConvergesTo x 0 := by
  let x : ℕ → ℝ := fun _ => 0
  have hx : ConvergesTo x 0 := part1_ultimately_constant_converges x 0 0 (fun _ _ => rfl)
  refine ⟨x, (vanishing_of_absolute_values x).mpr hx, hx⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.vanishing_of_absolute_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vanishing_of_absolute_values

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.vanishing_of_absolute_values_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vanishing_of_absolute_values_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
