/-
QuantBible — Lean 4 Formalization
Module 5 / Chapter 5: Fundamental Theorem of Algebra
Backlink: [[Proof of the Fundamental Theorem of Algebra (Minimum Modulus Principle)]]
-/

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fundamental Theorem of Algebra

Formalizes the Fundamental Theorem of Algebra over `ℂ`:
every polynomial `P : Polynomial ℂ` with `0 < P.natDegree` has at least one root `z : ℂ`.
Also records the degree-based equivalence with `Complex.exists_root`, the constant-polynomial
sensitivity counterexample (`P = C 1`), and a non-vacuity witness (`P = X^2 + 1`).
-/

-- Zone 1: Namespace & Module Documentation
namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FundamentalTheoremOfAlgebra

open Complex Polynomial

-- Zone 2: Definitions (Non-constant polynomial predicate & root predicate aliases)
/-- A complex polynomial is non-constant when its natural degree is strictly positive. -/
def IsNonConstantPoly (P : Polynomial ℂ) : Prop :=
  0 < P.natDegree

/-- `z` is a complex root of `P` if `P.eval z = 0`. -/
def HasComplexRoot (P : Polynomial ℂ) : Prop :=
  ∃ z : ℂ, P.IsRoot z

-- Zone 3: Helper Lemmas (Degree relation & constant-polynomial non-existence)
lemma natDegree_pos_iff_degree_pos (P : Polynomial ℂ) :
    0 < P.natDegree ↔ 0 < P.degree :=
  Polynomial.natDegree_pos_iff_degree_pos

lemma isRoot_iff_eval_eq_zero (P : Polynomial ℂ) (z : ℂ) :
    P.IsRoot z ↔ P.eval z = 0 :=
  Iff.rfl

-- Zone 4: Main Theorem (Fundamental Theorem of Algebra)
/-- **Fundamental Theorem of Algebra**: Every non-constant polynomial over `ℂ`
has at least one complex root. -/
theorem fundamental_theorem_of_algebra (P : Polynomial ℂ) (hP : 0 < P.natDegree) :
    ∃ z : ℂ, P.IsRoot z := by
  have hdeg : 0 < P.degree := (natDegree_pos_iff_degree_pos P).mp hP
  exact Complex.exists_root hdeg

-- Zone 5: Corollaries (Named predicate form & exact root evaluation form)
/-- Predicate-form corollary of the Fundamental Theorem of Algebra. -/
theorem has_complex_root_of_nonconstant (P : Polynomial ℂ) (hP : IsNonConstantPoly P) :
    HasComplexRoot P :=
  fundamental_theorem_of_algebra P hP

/-- Evaluation-form corollary: every non-constant complex polynomial vanishes at some `z : ℂ`. -/
theorem exists_eval_eq_zero (P : Polynomial ℂ) (hP : 0 < P.natDegree) :
    ∃ z : ℂ, P.eval z = 0 :=
  fundamental_theorem_of_algebra P hP

-- Zone 6: Non-Vacuity Witness & Sensitivity Counterexample
/-- Non-vacuity witness: `P = X ^ 2 + 1` has `natDegree = 2 > 0` and has root `I`. -/
theorem nonvacuity_witness_X_sq_add_one :
    0 < (X ^ 2 + 1 : Polynomial ℂ).natDegree ∧ (X ^ 2 + 1 : Polynomial ℂ).IsRoot I := by
  refine ⟨?_, ?_⟩
  · have h : (X ^ 2 + 1 : Polynomial ℂ).natDegree = 2 := by
      compute_degree!
    omega
  · simp [IsRoot, I_sq]

/-- Sensitivity counterexample: dropping `0 < P.natDegree` makes the conclusion false,
as witnessed by the nonzero constant polynomial `P = C 1`. -/
theorem counterexample_constant_one :
    ¬ ∃ z : ℂ, (C (1 : ℂ) : Polynomial ℂ).IsRoot z := by
  rintro ⟨z, hz⟩
  simp [IsRoot] at hz

-- Zone 7: Smoke Test / Exports Summary
example (P : Polynomial ℂ) (hP : 0 < P.natDegree) : ∃ z : ℂ, P.IsRoot z :=
  fundamental_theorem_of_algebra P hP

example : ¬ ∃ z : ℂ, (C (1 : ℂ) : Polynomial ℂ).IsRoot z :=
  counterexample_constant_one

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FundamentalTheoremOfAlgebra
