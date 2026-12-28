-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces - Chapter 1
# Target: Proposition: Orthogonality Properties of the Zero Vector
# Markdown Proof: [[Proof of Orthogonality Properties of the Zero Vector]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 6 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is modeled by `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), and the arbitrary
  inner product space is modeled by `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]`.
  Additional Lean-only technical typeclasses: None beyond the canonical `InnerProductSpace`
  and `RCLike` hierarchy.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

open scoped InnerProductSpace

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Part (a): The zero vector `0 : V` is orthogonal to every vector `v : V` in both slots of
the inner product, i.e., `⟪0, v⟫_𝕜 = 0` and `⟪v, 0⟫_𝕜 = 0`.
-/
theorem zero_vector_orthogonal_to_all
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v : V) :
    ⟪(0 : V), v⟫_𝕜 = 0 ∧ ⟪v, (0 : V)⟫_𝕜 = 0 := by
  -- Milestone 1: Zero in the first argument yields zero.
  have h_left : ⟪(0 : V), v⟫_𝕜 = 0 := inner_zero_left v
  -- Milestone 2: Zero in the second argument yields zero.
  have h_right : ⟪v, (0 : V)⟫_𝕜 = 0 := inner_zero_right v
  exact ⟨h_left, h_right⟩

/--
Part (b): A vector `v : V` is orthogonal to itself if and only if `v = 0`.
-/
theorem self_orthogonal_iff_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v : V) :
    ⟪v, v⟫_𝕜 = 0 ↔ v = 0 := by
  exact inner_self_eq_zero

/--
Combined statement: the zero vector is orthogonal to every vector in both slots, and it is
the unique vector in `V` orthogonal to itself.
-/
theorem orthogonality_properties_of_zero_vector
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] :
    (∀ v : V, ⟪(0 : V), v⟫_𝕜 = 0 ∧ ⟪v, (0 : V)⟫_𝕜 = 0) ∧
    (∀ v : V, ⟪v, v⟫_𝕜 = 0 ↔ v = 0) := by
  constructor
  · intro v
    exact zero_vector_orthogonal_to_all v
  · intro v
    exact self_orthogonal_iff_zero v

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `orthogonality_properties_of_zero_vector` are jointly
satisfiable by the non-degenerate inner product space `ℝ` over `ℝ`, with explicit witness
`v = 1` satisfying `⟪0, 1⟫_ℝ = 0` and `⟪1, 1⟫_ℝ ≠ 0`.
-/
lemma orthogonality_properties_of_zero_vector_witness :
    ∃ (v : ℝ),
      ⟪(0 : ℝ), v⟫_ℝ = 0 ∧
      ⟪v, (0 : ℝ)⟫_ℝ = 0 ∧
      ⟪v, v⟫_ℝ ≠ 0 ∧
      v ≠ 0 := by
  refine ⟨1, ?_, ?_, ?_, by norm_num⟩
  · exact (zero_vector_orthogonal_to_all (𝕜 := ℝ) (V := ℝ) 1).1
  · exact (zero_vector_orthogonal_to_all (𝕜 := ℝ) (V := ℝ) 1).2
  · intro h_self
    have h_zero : (1 : ℝ) = 0 := (self_orthogonal_iff_zero (𝕜 := ℝ) (V := ℝ) 1).mp h_self
    norm_num at h_zero

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.zero_vector_orthogonal_to_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_vector_orthogonal_to_all

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.self_orthogonal_iff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_orthogonal_iff_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.orthogonality_properties_of_zero_vector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonality_properties_of_zero_vector

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.orthogonality_properties_of_zero_vector_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonality_properties_of_zero_vector_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1
