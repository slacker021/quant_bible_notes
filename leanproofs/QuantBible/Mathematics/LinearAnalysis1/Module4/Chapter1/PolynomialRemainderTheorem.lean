-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Theorem: Polynomial Remainder Theorem
# Markdown Proof: [[Proof of the Polynomial Remainder Theorem]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` or `ℂ` to an arbitrary `[Field F]`, polynomials
  are represented via `Polynomial F`, and the evaluation point `λ` is named `a : F`.
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

-- Zone 3: Main Theorem Statement and Proof
/--
**Polynomial Remainder Theorem.**
For any field `F`, polynomial `p : Polynomial F`, and scalar `a : F`, there exists a
unique quotient polynomial `q : Polynomial F` such that
`p = (X - C a) * q + C (p.eval a)`.
-/
theorem polynomial_remainder_theorem {F : Type*} [Field F] (p : Polynomial F) (a : F) :
    ∃! q : Polynomial F, p = (X - C a) * q + C (p.eval a) := by
  refine ⟨p /ₘ (X - C a), ?_, ?_⟩
  · -- Existence: Euclidean division by the monic linear polynomial X - C a.
    have h_div : p %ₘ (X - C a) + (X - C a) * (p /ₘ (X - C a)) = p :=
      Polynomial.modByMonic_add_div p (X - C a)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval p a] at h_div
    rw [add_comm] at h_div
    exact h_div.symm
  · -- Uniqueness: Cancellation of the nonzero divisor X - C a in the domain F[X].
    intro q' hq'
    have h_div : p %ₘ (X - C a) + (X - C a) * (p /ₘ (X - C a)) = p :=
      Polynomial.modByMonic_add_div p (X - C a)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval p a, add_comm] at h_div
    have h_eq : (X - C a) * q' = (X - C a) * (p /ₘ (X - C a)) := by
      exact add_right_cancel (hq'.symm.trans h_div.symm)
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero a) h_eq

-- Zone 4: Non-Vacuity Witness
/--
Explicit non-degenerate witness over `ℝ`: for `p(z) = z² + 3` and `a = 2`,
we have `p = (X - C 2) * (X + 2) + C (p.eval 2)` with `p.eval 2 = 7`.
-/
theorem witness_polynomial_remainder_theorem :
    let p : Polynomial ℝ := X ^ 2 + 3
    let a : ℝ := 2
    p = (X - C a) * (X + 2) + C (p.eval a) ∧ p.eval a = 7 := by
  intro p a
  have h_eval : p.eval a = 7 := by
    simp [p, a]
    norm_num
  refine ⟨?_, h_eval⟩
  rw [h_eval]
  simp only [p, a, map_ofNat]
  ring

-- Zone 5: Axiom Audit
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.polynomial_remainder_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_remainder_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.witness_polynomial_remainder_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_polynomial_remainder_theorem

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
