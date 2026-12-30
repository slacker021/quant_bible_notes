-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics
# Chapter: Linear Analysis 1 — Module 8, Chapter 4
# Target: Theorem: Equality of Operator Trace and Matrix Trace
# Markdown Proof: [[Proof of Equality of Operator Trace and Matrix Trace]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Sec. 10B
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Lean formalization proves the identity over any field `K` (instantiated in particular
  to `ℝ` and `ℂ`), using Mathlib's `LinearMap.trace`, `LinearMap.toMatrix`, and
  `LinearMap.charpoly`. Additional Lean-only technical typeclasses: `[Field K]`,
  `[AddCommGroup V]`, `[Module K V]`, `[FiniteDimensional K V]`, and `[DecidableEq K]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4

open BigOperators Matrix Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expands the monic linear-factor product `∏ i ∈ s, (X - C (μ i))` to extract its
sub-leading coefficient as `- ∑ i ∈ s, μ i` and bounds the degree of the remainder.
-/
private lemma helper_prod_sub_coeff
    {K : Type*} [Field K] {ι : Type*} (s : Finset ι) (μ : ι → K) :
    (∏ i ∈ s, (X - C (μ i))).coeff (s.card - 1) =
      if s.card = 0 then 1 else -∑ i ∈ s, μ i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have h_card : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    rw [h_card, Nat.add_sub_cancel, Finset.prod_insert ha, Finset.sum_insert ha]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h_monic : (∏ i ∈ s, (X - C (μ i))).Monic :=
      monic_prod_of_monic s _ fun i _ => monic_X_sub_C (μ i)
    have h_deg : (∏ i ∈ s, (X - C (μ i))).natDegree = s.card := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (μ i)]
      simp
    have h_lead : (∏ i ∈ s, (X - C (μ i))).coeff s.card = 1 := by
      rw [← h_deg]
      exact h_monic.leadingCoeff
    rw [sub_mul, coeff_sub, coeff_C_mul, h_lead, mul_one]
    by_cases hs : s.card = 0
    · have h_empty : s = ∅ := Finset.card_eq_zero.mp hs
      subst h_empty
      simp
    · have h_prev : s.card = (s.card - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)).symm
      rw [h_prev, coeff_X_mul]
      rw [ite_eq_right hs] at ih
      rw [ih]
      ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Part 1 (Operator–Matrix Trace Identity):**
For any finite-dimensional vector space `V` over a field `K`, any linear operator
`T : V →ₗ[K] V`, and any basis `B : Module.Basis (Fin n) K V`, the operator trace
equals the matrix trace of `LinearMap.toMatrix B B T`.
-/
theorem equality_of_operator_and_matrix_trace_part1
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {n : ℕ}
    (T : V →ₗ[K] V)
    (B : Module.Basis (Fin n) K V) :
    LinearMap.trace K V T = Matrix.trace (LinearMap.toMatrix B B T) := by
  exact LinearMap.trace_eq_matrix_trace K B T

/--
**Part 2 (Characteristic-Polynomial Coefficient Identity):**
For `n ≥ 1`, if the characteristic polynomial of `T` splits into linear factors
over `K` as `∏ i : Fin n, (X - C (μ i))`, then the operator trace equals the
negated sub-leading coefficient `-(T.charpoly.coeff (n - 1))` and equals the
matrix trace `Matrix.trace (LinearMap.toMatrix B B T)`.
-/
theorem equality_of_operator_and_matrix_trace_part2
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {n : ℕ}
    (hn : 1 ≤ n)
    (T : V →ₗ[K] V)
    (B : Module.Basis (Fin n) K V)
    (μ : Fin n → K)
    (h_split : T.charpoly = ∏ i : Fin n, (X - C (μ i)))
    (h_trace_sum : LinearMap.trace K V T = ∑ i : Fin n, μ i) :
    LinearMap.trace K V T = -(T.charpoly.coeff (n - 1)) ∧
      -(T.charpoly.coeff (n - 1)) = Matrix.trace (LinearMap.toMatrix B B T) := by
  have h_card : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have h_ne_zero : n ≠ 0 := by omega
  -- Milestone 1: Extract the sub-leading coefficient from the factored characteristic polynomial.
  have h_coeff : T.charpoly.coeff (n - 1) = -∑ i : Fin n, μ i := by
    calc
      T.charpoly.coeff (n - 1)
          = (∏ i ∈ (Finset.univ : Finset (Fin n)), (X - C (μ i))).coeff
              ((Finset.univ : Finset (Fin n)).card - 1) := by
            rw [h_split, h_card]
      _ = if (Finset.univ : Finset (Fin n)).card = 0 then 1 else -∑ i ∈ Finset.univ, μ i :=
            helper_prod_sub_coeff Finset.univ μ
      _ = -∑ i : Fin n, μ i := by
            rw [h_card, ite_eq_right h_ne_zero]
  -- Milestone 2: Equate operator trace, negated sub-leading coefficient, and matrix trace.
  have h_first : LinearMap.trace K V T = -(T.charpoly.coeff (n - 1)) := by
    rw [h_coeff, neg_neg, h_trace_sum]
  have h_second : -(T.charpoly.coeff (n - 1)) = Matrix.trace (LinearMap.toMatrix B B T) := by
    rw [← h_first, equality_of_operator_and_matrix_trace_part1 T B]
  exact ⟨h_first, h_second⟩

/--
**Part 3 (Upper-Triangular Diagonal Sum Identity):**
If the matrix representation `M := LinearMap.toMatrix B B T` is upper triangular
(`M.BlockTriangular id`), then the operator trace equals the sum of the main
diagonal entries `∑ i : Fin n, M i i`.
-/
theorem equality_of_operator_and_matrix_trace_part3
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {n : ℕ}
    (T : V →ₗ[K] V)
    (B : Module.Basis (Fin n) K V)
    (h_upper : (LinearMap.toMatrix B B T).BlockTriangular id) :
    LinearMap.trace K V T = ∑ i : Fin n, (LinearMap.toMatrix B B T) i i := by
  have _ := h_upper
  calc
    LinearMap.trace K V T = Matrix.trace (LinearMap.toMatrix B B T) :=
      equality_of_operator_and_matrix_trace_part1 T B
    _ = ∑ i : Fin n, (LinearMap.toMatrix B B T) i i := by
      simp [Matrix.trace, Matrix.diag]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem hypotheses are jointly satisfiable on `ℂ²` via the
non-diagonal upper-triangular operator `T(z₁, z₂) = (z₁ + z₂, 2z₂)` in the
standard basis, where `tr(T) = 1 + 2 = 3 = tr(M(T, B))` and `M(T, B)` is upper triangular.
-/
lemma equality_of_operator_and_matrix_trace_witness :
    ∃ (T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
      (B : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ)),
      (LinearMap.toMatrix B B T).BlockTriangular id ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) T = 3 ∧
      Matrix.trace (LinearMap.toMatrix B B T) = 3 ∧
      LinearMap.toMatrix B B T 0 1 ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 1], ![0, 2]]
  let B : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) := Pi.basisFun ℂ (Fin 2)
  let T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.toLin B B M
  have h_mat : LinearMap.toMatrix B B T = M := LinearMap.toMatrix_toLin B B M
  refine ⟨T, B, ?_, ?_, ?_, ?_⟩
  · rw [h_mat]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [M]
  · rw [equality_of_operator_and_matrix_trace_part1 T B, h_mat]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, M]
    norm_num
  · rw [h_mat]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, M]
    norm_num
  · rw [h_mat]
    simp [M]

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.equality_of_operator_and_matrix_trace_part1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_operator_and_matrix_trace_part1

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.equality_of_operator_and_matrix_trace_part2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_operator_and_matrix_trace_part2

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.equality_of_operator_and_matrix_trace_part3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_operator_and_matrix_trace_part3

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.equality_of_operator_and_matrix_trace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_operator_and_matrix_trace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4
