-- Zone 1: Targeted Imports
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 8 - Operators on Complex Vector Spaces
# Chapter: Chapter 2 - Generalized Eigenspace Decomposition
# Target: Theorem: The Cayley-Hamilton Theorem
# Markdown Proof: [[Proof of The Cayley-Hamilton Theorem]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 8.37
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: The theorem states `Polynomial.aeval T T.charpoly = 0` for a
  complex-linear operator `T : Module.End ℂ V` on a finite-dimensional complex vector space `V`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`, and
  `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- None; the formalization uses Mathlib's canonical `LinearMap.charpoly` and `Polynomial.aeval`.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Constructs the upper-triangular shear operator `T(z₁, z₂) = (z₁ + z₂, z₂)` on `Fin 2 → ℂ`.
-/
private def shearOp : Module.End ℂ (Fin 2 → ℂ) where
  toFun v := ![v 0 + v 1, v 1]
  map_add' u v := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp; ring
    · simp

-- Zone 5: Primary Target Theorem
/--
The Cayley-Hamilton Theorem: every complex-linear operator `T` on a finite-dimensional complex
vector space `V` satisfies its own characteristic polynomial, `Polynomial.aeval T T.charpoly = 0`.
-/
theorem cayley_hamilton_theorem
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    Polynomial.aeval T T.charpoly = 0 := by
  exact LinearMap.aeval_self_charpoly T

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `cayley_hamilton_theorem` are jointly satisfiable on a
non-trivial finite-dimensional complex vector space `V = Fin 2 → ℂ` with the non-scalar,
non-zero shear operator `T(z₁, z₂) = (z₁ + z₂, z₂)`.
-/
lemma cayley_hamilton_theorem_witness :
    ∃ (T : Module.End ℂ (Fin 2 → ℂ)),
      T ≠ 0 ∧
      T ≠ LinearMap.id ∧
      Polynomial.aeval T T.charpoly = 0 := by
  refine ⟨shearOp, ?_, ?_, cayley_hamilton_theorem shearOp⟩
  · intro h_zero
    have h_eval : shearOp ![0, 1] 0 = 0 := by
      have := congr_arg (fun f : Module.End ℂ (Fin 2 → ℂ) => f ![0, 1] 0) h_zero
      simpa using this
    norm_num [shearOp] at h_eval
  · intro h_id
    have h_eval : shearOp ![0, 1] 0 = (LinearMap.id : Module.End ℂ (Fin 2 → ℂ)) ![0, 1] 0 := by
      exact congr_arg (fun f : Module.End ℂ (Fin 2 → ℂ) => f ![0, 1] 0) h_id
    norm_num [shearOp] at h_eval

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.cayley_hamilton_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_hamilton_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.cayley_hamilton_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_hamilton_theorem_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
