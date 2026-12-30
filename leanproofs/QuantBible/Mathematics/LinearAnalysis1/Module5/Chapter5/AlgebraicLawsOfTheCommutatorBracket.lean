-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 5 - Commuting Operators
# Target: Proposition: Algebraic Laws of the Commutator Bracket
# Markdown Proof: [[Proof of Algebraic Laws of the Commutator Bracket]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  and `[FiniteDimensional F V]` for the matrix correspondence.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter5

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the commutator bracket `[S, T] := S * T - T * S` of two linear operators
on a vector space `V` over `F`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5,
DOI: `10.1007/978-3-031-41026-0`.
-/
def opComm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S T : V →ₗ[F] V) : V →ₗ[F] V :=
  S * T - T * S

/--
Verifies that `opComm S T = 0` if and only if `S` and `T` commute.
-/
lemma opComm_eq_zero_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S T : V →ₗ[F] V) :
    opComm S T = 0 ↔ S * T = T * S := by
  exact sub_eq_zero

/--
Defines the matrix commutator bracket `[A, B] := A * B - B * A` of two square matrices.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5,
DOI: `10.1007/978-3-031-41026-0`.
-/
def matComm {F : Type*} {n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (A B : Matrix n n F) : Matrix n n F :=
  A * B - B * A

-- Zone 5: Primary Target Theorems
/--
Establishes the bilinear, alternating, antisymmetric, Leibniz derivation, and Jacobi
laws for the operator commutator bracket.
-/
theorem commutator_algebraic_laws
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (R S T U : V →ₗ[F] V) (c₁ c₂ : F) :
    opComm (c₁ • R + c₂ • S) T = c₁ • opComm R T + c₂ • opComm S T ∧
    opComm R (c₁ • S + c₂ • T) = c₁ • opComm R S + c₂ • opComm R T ∧
    opComm S S = 0 ∧
    opComm S T = -opComm T S ∧
    opComm S (T * U) = opComm S T * U + T * opComm S U ∧
    opComm (S * T) U = S * opComm T U + opComm S U * T ∧
    opComm R (opComm S T) + opComm S (opComm T R) + opComm T (opComm R S) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v; simp [opComm, sub_eq_add_neg]; module
  · ext v; simp [opComm, sub_eq_add_neg]; module
  · simp [opComm]
  · simp [opComm]
  · simp only [opComm, mul_sub, sub_mul, mul_assoc]
    abel
  · simp only [opComm, mul_sub, sub_mul, mul_assoc]
    abel
  · simp only [opComm, mul_sub, sub_mul, mul_assoc]
    abel

/--
Establishes that the matrix representation of the operator commutator equals the matrix
commutator of the corresponding matrices in any finite basis.
-/
theorem commutator_matrix_correspondence
    {F V : Type*} {ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F V) (S T : V →ₗ[F] V) :
    LinearMap.toMatrix b b (opComm S T) =
      matComm (LinearMap.toMatrix b b S) (LinearMap.toMatrix b b T) := by
  simp [opComm, matComm, map_sub, LinearMap.toMatrix_mul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the algebraic laws hold on a non-trivial two-dimensional space
where the commutator bracket is nonzero.
-/
lemma commutator_algebraic_laws_witness :
    ∃ (S T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)), opComm S T ≠ 0 := by
  let S : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v 1, 0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![0, v 0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  refine ⟨S, T, ?_⟩
  intro h_zero
  have h_eval := congr_arg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) => f ![1, 0] 0) h_zero
  simp [opComm, S, T] at h_eval

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.opComm_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opComm_eq_zero_iff

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.commutator_algebraic_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutator_algebraic_laws

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.commutator_matrix_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutator_matrix_correspondence

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.commutator_algebraic_laws_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutator_algebraic_laws_witness

end QuantBible.LinearAnalysis1.Module5.Chapter5
