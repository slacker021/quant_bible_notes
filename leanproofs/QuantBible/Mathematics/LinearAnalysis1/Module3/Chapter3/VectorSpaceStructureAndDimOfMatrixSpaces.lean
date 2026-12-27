-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 3 - Matrices
# Target: Proposition 1 & Proposition 2: Vector Space Structure and Dimension of Matrix Spaces
# Markdown Proof: [[Proof of Vector Space Structure and Dimension of Matrix Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3C, 3.40
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` or `ℂ` to any `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- The canonical Mathlib type `Matrix (Fin m) (Fin n) 𝔽` and `Matrix.single` are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Evaluates a double finite sum of scaled standard matrix units at an arbitrary entry `(r, s)`.
-/
private lemma double_sum_single_apply
    {𝔽 : Type*} [Field 𝔽] {m n : ℕ}
    (c : Fin m → Fin n → 𝔽) (r : Fin m) (s : Fin n) :
    (∑ j : Fin m, ∑ k : Fin n, c j k • Matrix.single j k (1 : 𝔽)) r s = c r s := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  calc
    ∑ j : Fin m, ∑ k : Fin n, c j k * (if j = r ∧ k = s then (1 : 𝔽) else 0)
      = ∑ j : Fin m, ∑ k : Fin n, (if j = r ∧ k = s then c j k else 0) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
    _ = ∑ j : Fin m, (if j = r then c j s else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = r
        · simp [hj]
        · simp [hj]
    _ = c r s := by simp

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Verifies all eight vector space axioms entrywise for `Matrix (Fin m) (Fin n) 𝔽`
over a field `𝔽`, establishing that the space of `m`-by-`n` matrices is a vector
space over `𝔽` under entrywise addition and scalar multiplication.
-/
theorem matrix_vector_space_axioms
    {𝔽 : Type*} [Field 𝔽] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (A B C : Matrix (Fin m) (Fin n) 𝔽)
    (lam mu : 𝔽) :
    (A + B = B + A) ∧
    ((A + B) + C = A + (B + C)) ∧
    (A + 0 = A) ∧
    (A + (-A) = 0) ∧
    ((1 : 𝔽) • A = A) ∧
    ((lam * mu) • A = lam • (mu • A)) ∧
    (lam • (A + B) = lam • A + lam • B) ∧
    ((lam + mu) • A = lam • A + mu • A) := by
  have _ : 0 < m * n := Nat.mul_pos hm hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Commutativity of addition
    ext j k
    calc
      (A + B) j k = A j k + B j k := rfl
      _ = B j k + A j k := add_comm (A j k) (B j k)
      _ = (B + A) j k := rfl
  · -- 2. Associativity of addition
    ext j k
    calc
      ((A + B) + C) j k = (A j k + B j k) + C j k := rfl
      _ = A j k + (B j k + C j k) := add_assoc (A j k) (B j k) (C j k)
      _ = (A + (B + C)) j k := rfl
  · -- 3. Additive identity
    ext j k
    calc
      (A + 0) j k = A j k + 0 := rfl
      _ = A j k := add_zero (A j k)
  · -- 4. Additive inverse
    ext j k
    calc
      (A + (-A)) j k = A j k + (-A j k) := rfl
      _ = 0 := add_neg_cancel (A j k)
      _ = (0 : Matrix (Fin m) (Fin n) 𝔽) j k := rfl
  · -- 5. Multiplicative identity
    ext j k
    calc
      ((1 : 𝔽) • A) j k = (1 : 𝔽) * A j k := rfl
      _ = A j k := one_mul (A j k)
  · -- 6. Associativity of scalar multiplication
    ext j k
    calc
      ((lam * mu) • A) j k = (lam * mu) * A j k := rfl
      _ = lam * (mu * A j k) := mul_assoc lam mu (A j k)
      _ = (lam • (mu • A)) j k := rfl
  · -- 7. Left distributivity
    ext j k
    calc
      (lam • (A + B)) j k = lam * (A j k + B j k) := rfl
      _ = lam * A j k + lam * B j k := mul_add lam (A j k) (B j k)
      _ = (lam • A + lam • B) j k := rfl
  · -- 8. Right distributivity
    ext j k
    calc
      ((lam + mu) • A) j k = (lam + mu) * A j k := rfl
      _ = lam * A j k + mu * A j k := add_mul lam mu (A j k)
      _ = (lam • A + mu • A) j k := rfl

/--
Establishes that the standard matrix units `Matrix.single j k 1` are pairwise
distinct, span `Matrix (Fin m) (Fin n) 𝔽`, are linearly independent over `𝔽`,
and yield `Module.finrank 𝔽 (Matrix (Fin m) (Fin n) 𝔽) = m * n`.
-/
theorem matrix_standard_basis_and_finrank
    {𝔽 : Type*} [Field 𝔽] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    (∀ (j r : Fin m) (k s : Fin n),
      (j, k) ≠ (r, s) →
        Matrix.single j k (1 : 𝔽) ≠ Matrix.single r s (1 : 𝔽)) ∧
    (∀ A : Matrix (Fin m) (Fin n) 𝔽,
      A = ∑ j : Fin m, ∑ k : Fin n, A j k • Matrix.single j k (1 : 𝔽)) ∧
    (∀ c : Fin m → Fin n → 𝔽,
      (∑ j : Fin m, ∑ k : Fin n, c j k • Matrix.single j k (1 : 𝔽)) = 0 →
        ∀ r s, c r s = 0) ∧
    Module.finrank 𝔽 (Matrix (Fin m) (Fin n) 𝔽) = m * n := by
  have _ : 0 < m * n := Nat.mul_pos hm hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Pairwise distinctness of standard matrix units
    intro j r k s hne heq
    have h_entry : Matrix.single j k (1 : 𝔽) j k = Matrix.single r s (1 : 𝔽) j k :=
      congr_fun (congr_fun heq j) k
    have h_lhs : Matrix.single j k (1 : 𝔽) j k = 1 := by simp
    have h_rhs : Matrix.single r s (1 : 𝔽) j k = 0 := by
      rw [Matrix.single_apply]
      have h_cond : ¬ (r = j ∧ s = k) := by
        rintro ⟨rfl, rfl⟩
        exact hne rfl
      simp [h_cond]
    rw [h_lhs, h_rhs] at h_entry
    exact one_ne_zero h_entry
  · -- Spanning property
    intro A
    ext r s
    exact (double_sum_single_apply A r s).symm
  · -- Linear independence
    intro c h_zero r s
    have h_eval : (∑ j : Fin m, ∑ k : Fin n, c j k • Matrix.single j k (1 : 𝔽)) r s =
        (0 : Matrix (Fin m) (Fin n) 𝔽) r s :=
      congr_fun (congr_fun h_zero r) s
    rw [double_sum_single_apply] at h_eval
    exact h_eval
  · -- Dimension equals m * n
    rw [Module.finrank_eq_card_basis (Matrix.stdBasis 𝔽 (Fin m) (Fin n))]
    simp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses `0 < m` and `0 < n` are jointly satisfiable by
`m = 2`, `n = 3` over `ℝ`, with an explicit non-zero matrix witness `A`.
-/
lemma matrix_space_witness :
    ∃ (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ),
      A ≠ 0 ∧ A ⟨0, hm⟩ ⟨0, hn⟩ = 1 := by
  refine ⟨2, 3, by norm_num, by norm_num, Matrix.of ![![1, 0, 0], ![0, 1, 0]], ?_, ?_⟩
  · intro h_zero
    have h00 : (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]]) 0 0 = 0 :=
      congr_fun (congr_fun h_zero 0) 0
    norm_num at h00
  · norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_vector_space_axioms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_vector_space_axioms

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_standard_basis_and_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_standard_basis_and_finrank

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_space_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_space_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
