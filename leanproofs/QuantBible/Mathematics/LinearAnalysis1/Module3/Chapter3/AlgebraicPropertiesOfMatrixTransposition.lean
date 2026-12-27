-- Zone 1: Targeted Imports
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3, Chapter 3 - Matrices
# Target: Proposition 1 & Proposition 2: Algebraic Properties of Matrix Transposition
# Markdown Proof: [[Proof of Algebraic Properties of Matrix Transposition]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3C (Matrices),
  Exercise 3C.10 / Proposition on Matrix Transposition
# Signature Fidelity Note: The Markdown statement considers scalars in `ℝ` or `ℂ` and dimensions
  `m, n, p : ℕ` (with `m, n, p ≥ 1` in Proposition 1 and arbitrary `m, n, p : ℕ` in Proposition 2).
  In Lean 4, the scalar field is generalized to any `[Field 𝔽]`, which includes both `ℝ` and `ℂ`.
  Matrices are represented canonically by `Matrix (Fin m) (Fin n) 𝔽` and transpose by
  `Matrix.transpose` (`ᵀ`). Additional Lean-only technical typeclasses: `[Field 𝔽]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3

open Matrix BigOperators

-- Shared ambient scalar field
variable {𝔽 : Type*} [Field 𝔽]

section Proposition1

/--
Additivity of matrix transposition: for any `A, B ∈ 𝔽^{m, n}`,
`(A + B)ᵀ = Aᵀ + Bᵀ`.
-/
theorem transpose_add_eq
    {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) 𝔽) :
    (A + B)ᵀ = Aᵀ + Bᵀ := by
  ext k j
  calc
    (A + B)ᵀ k j = (A + B) j k := rfl
    _ = A j k + B j k := rfl
    _ = Aᵀ k j + Bᵀ k j := rfl
    _ = (Aᵀ + Bᵀ) k j := rfl

/--
Homogeneity of matrix transposition: for any `c ∈ 𝔽` and `A ∈ 𝔽^{m, n}`,
`(c • A)ᵀ = c • Aᵀ`.
-/
theorem transpose_smul_eq
    {m n : ℕ}
    (c : 𝔽)
    (A : Matrix (Fin m) (Fin n) 𝔽) :
    (c • A)ᵀ = c • Aᵀ := by
  ext k j
  calc
    (c • A)ᵀ k j = (c • A) j k := rfl
    _ = c * A j k := rfl
    _ = c * Aᵀ k j := rfl
    _ = (c • Aᵀ) k j := rfl

/--
The transposition map `Φ(X) = Xᵀ` from `𝔽^{m, n}` to `𝔽^{n, m}` is an `𝔽`-linear map.
-/
def transposeLinearMap (m n : ℕ) :
    Matrix (Fin m) (Fin n) 𝔽 →ₗ[𝔽] Matrix (Fin n) (Fin m) 𝔽 where
  toFun := Matrix.transpose
  map_add' := transpose_add_eq
  map_smul' := transpose_smul_eq

omit [Field 𝔽] in
/--
Involution property of matrix transposition: for any `A ∈ 𝔽^{m, n}`,
`(Aᵀ)ᵀ = A`.
-/
theorem transpose_involution
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝔽) :
    Aᵀᵀ = A := by
  ext j k
  calc
    Aᵀᵀ j k = Aᵀ k j := rfl
    _ = A j k := rfl

/--
Non-vacuity and non-degeneracy witness for Proposition 1 using `m = n = 2`,
`A = ![![1, 1], ![0, 1]]`, `B = ![![1, 0], ![0, 1]]`, and `c = 1 + 1`.
-/
lemma proposition_1_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) 𝔽) (c : 𝔽),
      (A + B)ᵀ = Aᵀ + Bᵀ ∧
      (c • A)ᵀ = c • Aᵀ ∧
      Aᵀᵀ = A ∧
      A ≠ B ∧
      Aᵀ ≠ A := by
  let A : Matrix (Fin 2) (Fin 2) 𝔽 := ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) 𝔽 := ![![1, 0], ![0, 1]]
  let c : 𝔽 := 1 + 1
  refine ⟨A, B, c, transpose_add_eq A B, transpose_smul_eq c A, transpose_involution A, ?_, ?_⟩
  · intro h_eq
    have h01 : A 0 1 = B 0 1 := congrFun (congrFun h_eq 0) 1
    simp [A, B] at h01
  · intro h_eq
    have h01 : Aᵀ 0 1 = A 0 1 := congrFun (congrFun h_eq 0) 1
    change A 1 0 = A 0 1 at h01
    simp [A] at h01

end Proposition1

section Proposition2

/--
Boundary case of Proposition 2 when the inner dimension `n = 0`:
both `(A * C)ᵀ` and `Cᵀ * Aᵀ` equal the zero matrix.
-/
theorem transpose_mul_zero_inner
    {m p : ℕ}
    (A : Matrix (Fin m) (Fin 0) 𝔽)
    (C : Matrix (Fin 0) (Fin p) 𝔽) :
    (A * C)ᵀ = (0 : Matrix (Fin p) (Fin m) 𝔽) ∧
    Cᵀ * Aᵀ = (0 : Matrix (Fin p) (Fin m) 𝔽) := by
  constructor
  · ext k j
    simp [Matrix.mul_apply]
  · ext k j
    simp [Matrix.mul_apply]

/--
Reverse-order law for matrix transposition: for any nonnegative integers `m, n, p`
and matrices `A ∈ 𝔽^{m, n}` and `C ∈ 𝔽^{n, p}`, `(A * C)ᵀ = Cᵀ * Aᵀ`.
This single proof covers both the boundary cases (`m = 0`, `p = 0`, or `n = 0`)
and the general case (`m, n, p ≥ 1`).
-/
theorem transpose_mul_eq
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (C : Matrix (Fin n) (Fin p) 𝔽) :
    (A * C)ᵀ = Cᵀ * Aᵀ := by
  ext k j
  calc
    (A * C)ᵀ k j = (A * C) j k := rfl
    _ = ∑ r : Fin n, A j r * C r k := by rfl
    _ = ∑ r : Fin n, C r k * A j r := by
      refine Finset.sum_congr rfl ?_
      intro r _
      exact mul_comm (A j r) (C r k)
    _ = ∑ r : Fin n, Cᵀ k r * Aᵀ r j := rfl
    _ = (Cᵀ * Aᵀ) k j := rfl

/--
Non-vacuity and non-degeneracy witness for Proposition 2 using `m = n = p = 2`,
`A = ![![1, 1], ![0, 1]]`, and `C = ![![1, 0], ![1, 1]]`.
-/
lemma proposition_2_witness :
    ∃ (A C : Matrix (Fin 2) (Fin 2) 𝔽),
      (A * C)ᵀ = Cᵀ * Aᵀ ∧
      (A * C) 0 0 = 1 + 1 ∧
      A ≠ C := by
  let A : Matrix (Fin 2) (Fin 2) 𝔽 := ![![1, 1], ![0, 1]]
  let C : Matrix (Fin 2) (Fin 2) 𝔽 := ![![1, 0], ![1, 1]]
  refine ⟨A, C, transpose_mul_eq A C, ?_, ?_⟩
  · change ∑ r : Fin 2, A 0 r * C r 0 = 1 + 1
    simp [A, C, Fin.sum_univ_two]
  · intro h_eq
    have h01 : A 0 1 = C 0 1 := congrFun (congrFun h_eq 0) 1
    simp [A, C] at h01

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.transpose_add_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transpose_add_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.transpose_smul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transpose_smul_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.transposeLinearMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transposeLinearMap

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.transpose_involution' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms transpose_involution

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.proposition_1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.transpose_mul_zero_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transpose_mul_zero_inner

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.transpose_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transpose_mul_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.proposition_2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
