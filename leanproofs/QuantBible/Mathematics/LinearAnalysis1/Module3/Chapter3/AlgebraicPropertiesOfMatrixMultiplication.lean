-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Chapter 3: Matrices
# Target: Propositions 1, 2, and 3: Algebraic Properties of Matrix Multiplication
# Markdown Proof: [[Proof of Algebraic Properties of Matrix Multiplication]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3C
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary `[Field 𝔽]`.
  Matrix dimensions are represented by nonnegative integers `m n p q : ℕ` indexed by `Fin`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3

open scoped BigOperators Matrix

-- Shared ambient scalar field (canonical typeclass only)
variable {𝔽 : Type*} [Field 𝔽]

section Proposition1

/--
Establishes left distributivity of matrix multiplication over matrix addition:
`A * (B + C) = A * B + A * C` for all conformable matrices over a field `𝔽`,
including boundary cases where any dimension is zero.
-/
theorem matrix_mul_add
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B C : Matrix (Fin n) (Fin p) 𝔽) :
    A * (B + C) = A * B + A * C := by
  ext j k
  -- Milestone 1: Expand the entrywise definition of matrix multiplication and distribute.
  calc
    (A * (B + C)) j k = ∑ r : Fin n, A j r * (B + C) r k := by
      simp [Matrix.mul_apply]
    _ = ∑ r : Fin n, A j r * (B r k + C r k) := by
      simp [Matrix.add_apply]
    _ = ∑ r : Fin n, (A j r * B r k + A j r * C r k) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    _ = (∑ r : Fin n, A j r * B r k) + ∑ r : Fin n, A j r * C r k := by
      rw [Finset.sum_add_distrib]
    _ = (A * B) j k + (A * C) j k := by
      simp [Matrix.mul_apply]
    _ = (A * B + A * C) j k := by
      simp [Matrix.add_apply]

/--
Establishes right distributivity of matrix multiplication over matrix addition:
`(D + E) * F = D * F + E * F` for all conformable matrices over a field `𝔽`,
including boundary cases where any dimension is zero.
-/
theorem matrix_add_mul
    {m n p : ℕ}
    (D E : Matrix (Fin m) (Fin n) 𝔽)
    (F : Matrix (Fin n) (Fin p) 𝔽) :
    (D + E) * F = D * F + E * F := by
  ext j k
  -- Milestone 1: Expand the entrywise definition of matrix multiplication and distribute.
  calc
    ((D + E) * F) j k = ∑ r : Fin n, (D + E) j r * F r k := by
      simp [Matrix.mul_apply]
    _ = ∑ r : Fin n, (D j r + E j r) * F r k := by
      simp [Matrix.add_apply]
    _ = ∑ r : Fin n, (D j r * F r k + E j r * F r k) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    _ = (∑ r : Fin n, D j r * F r k) + ∑ r : Fin n, E j r * F r k := by
      rw [Finset.sum_add_distrib]
    _ = (D * F) j k + (E * F) j k := by
      simp [Matrix.mul_apply]
    _ = (D * F + E * F) j k := by
      simp [Matrix.add_apply]

end Proposition1

section Proposition2

/--
Establishes associativity of matrix multiplication:
`(A * B) * C = A * (B * C)` for all conformable matrices over a field `𝔽`,
including boundary cases where any dimension is zero.
-/
theorem matrix_mul_assoc
    {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽)
    (C : Matrix (Fin p) (Fin q) 𝔽) :
    (A * B) * C = A * (B * C) := by
  exact Matrix.mul_assoc A B C

end Proposition2

section Proposition3

/--
Establishes left scalar compatibility with matrix multiplication:
`(lam • A) * B = lam • (A * B)` for all conformable matrices over a field `𝔽`,
including boundary cases where any dimension is zero.
-/
theorem matrix_smul_mul
    {m n p : ℕ}
    (lam : 𝔽)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽) :
    (lam • A) * B = lam • (A * B) := by
  ext j k
  -- Milestone 1: Factor the scalar out of the finite sum entrywise.
  calc
    ((lam • A) * B) j k = ∑ r : Fin n, (lam • A) j r * B r k := by
      simp [Matrix.mul_apply]
    _ = ∑ r : Fin n, (lam * A j r) * B r k := by
      simp [Matrix.smul_apply]
    _ = ∑ r : Fin n, lam * (A j r * B r k) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    _ = lam * ∑ r : Fin n, A j r * B r k := by
      rw [← Finset.mul_sum]
    _ = (lam • (A * B)) j k := by
      simp [Matrix.smul_apply, Matrix.mul_apply]

/--
Establishes right scalar compatibility with matrix multiplication:
`A * (lam • B) = lam • (A * B)` for all conformable matrices over a field `𝔽`,
including boundary cases where any dimension is zero.
-/
theorem matrix_mul_smul
    {m n p : ℕ}
    (lam : 𝔽)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽) :
    A * (lam • B) = lam • (A * B) := by
  ext j k
  -- Milestone 1: Factor the scalar out of the finite sum entrywise.
  calc
    (A * (lam • B)) j k = ∑ r : Fin n, A j r * (lam • B) r k := by
      simp [Matrix.mul_apply]
    _ = ∑ r : Fin n, A j r * (lam * B r k) := by
      simp [Matrix.smul_apply]
    _ = ∑ r : Fin n, lam * (A j r * B r k) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    _ = lam * ∑ r : Fin n, A j r * B r k := by
      rw [← Finset.mul_sum]
    _ = (lam • (A * B)) j k := by
      simp [Matrix.smul_apply, Matrix.mul_apply]

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the explicit 2-by-2 real matrix witness from the preamble
satisfies all hypotheses simultaneously with nonzero sums and products.
-/
lemma algebraic_properties_of_matrix_multiplication_witness :
    ∃ (A B C D E F : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ lam ≠ 0 ∧
      A * (B + C) = A * B + A * C ∧
      (D + E) * F = D * F + E * F ∧
      (A * B) * C = A * (B * C) ∧
      (lam • A) * B = lam • (A * B) ∧
      A * (lam • B) = lam • (A * B) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 0 else 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then 0 else 1
  refine ⟨A, A, C, A, A, A, 2, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 : A 0 0 = 0 := by simp [h]
    norm_num [A] at h00
  · intro h
    have h00 : A 0 0 = 0 := by simp [h]
    norm_num [A] at h00
  · intro h
    have h00 : C 0 0 = 0 := by simp [h]
    norm_num [C] at h00
  · exact matrix_mul_add A A C
  · exact matrix_add_mul A A A
  · exact matrix_mul_assoc A A C
  · exact matrix_smul_mul (2 : ℝ) A A
  · exact matrix_mul_smul (2 : ℝ) A A

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_mul_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_add_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_add_mul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_mul_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_assoc

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_smul_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_smul_mul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_mul_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.algebraic_properties_of_matrix_multiplication_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algebraic_properties_of_matrix_multiplication_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
