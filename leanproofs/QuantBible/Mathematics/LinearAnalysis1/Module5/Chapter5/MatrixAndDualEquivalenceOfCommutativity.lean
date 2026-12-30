-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 5 - Commuting Operators
# Target: Proposition: Matrix and Dual Equivalence of Commutativity
# Markdown Proof: [[Proof of Matrix and Dual Equivalence of Commutativity]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[Fintype ι]`, `[DecidableEq ι]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter5

-- Zone 5: Primary Target Theorem
/--
Establishes that commutativity of two linear operators on a finite-dimensional vector space
is equivalent to commutativity of their matrices in a fixed basis, and to commutativity of
their dual operators.
-/
theorem matrix_and_dual_equivalence_of_commutativity
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F V) (S T : V →ₗ[F] V) :
    (S * T = T * S ↔
      LinearMap.toMatrix b b S * LinearMap.toMatrix b b T =
      LinearMap.toMatrix b b T * LinearMap.toMatrix b b S) ∧
    (S * T = T * S ↔
      S.dualMap * T.dualMap = T.dualMap * S.dualMap) := by
  constructor
  · constructor
    · intro h_comm
      have h_mul : LinearMap.toMatrix b b (S * T) = LinearMap.toMatrix b b (T * S) := by
        rw [h_comm]
      simpa [LinearMap.toMatrix_mul] using h_mul
    · intro h_mat
      have h_mul : LinearMap.toMatrix b b (S * T) = LinearMap.toMatrix b b (T * S) := by
        simpa [LinearMap.toMatrix_mul] using h_mat
      exact (LinearMap.toMatrix b b).injective h_mul
  · constructor
    · intro h_comm
      ext φ v
      change φ ((T * S) v) = φ ((S * T) v)
      rw [h_comm]
    · intro h_dual
      have h_eq : ∀ (φ : Module.Dual F V) (v : V), φ ((T * S) v) = φ ((S * T) v) := by
        intro φ v
        exact congr_arg (fun f => f φ v) h_dual
      ext v
      by_contra h_ne
      have h_sub_ne : (T * S) v - (S * T) v ≠ 0 := sub_ne_zero.mpr (Ne.symm h_ne)
      have h_exists_coord : ∃ i : ι, b.repr ((T * S) v - (S * T) v) i ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply h_sub_ne
        exact b.repr.injective (by ext i; simpa using h_all i)
      obtain ⟨i, hi⟩ := h_exists_coord
      have h_dual_eq := h_eq (b.coord i) v
      have h_zero : b.repr ((T * S) v - (S * T) v) i = 0 := by
        simpa [Module.Basis.coord_apply, map_sub] using sub_eq_zero.mpr h_dual_eq
      exact hi h_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the equivalence holds for a non-trivial commuting pair on `ℚ²`.
-/
lemma matrix_and_dual_equivalence_witness :
    ∃ (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ))
      (S T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      S * T = T * S ∧
      S ≠ LinearMap.id ∧
      T ≠ LinearMap.id := by
  let b := Pi.basisFun ℚ (Fin 2)
  let S : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := (2 : ℚ) • LinearMap.id
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := (3 : ℚ) • LinearMap.id
  refine ⟨b, S, T, ?_, ?_, ?_⟩
  · ext v i; simp [S, T]; ring
  · intro h_eq
    have h_val := congr_arg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) => f ![1, 0] 0) h_eq
    norm_num [S] at h_val
  · intro h_eq
    have h_val := congr_arg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) => f ![1, 0] 0) h_eq
    norm_num [T] at h_val

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.matrix_and_dual_equivalence_of_commutativity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_and_dual_equivalence_of_commutativity

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.matrix_and_dual_equivalence_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_and_dual_equivalence_witness

end QuantBible.LinearAnalysis1.Module5.Chapter5
