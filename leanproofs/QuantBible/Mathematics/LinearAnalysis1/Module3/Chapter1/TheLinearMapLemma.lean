-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 1
# Target: Lemma: The Linear Map Lemma
# Markdown Proof: [[Proof of the Linear Map Lemma]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3A, Theorem 3.4 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ or ℂ to an arbitrary field 𝕜 via `[Field 𝕜]`
  to maintain coordinate-free generality. The basis list `v₁, ..., vₙ` is represented
  by a `Module.Basis (Fin n) 𝕜 V` indexed by `Fin n` (with `n = 0` covering the empty basis).
  Additional Lean-only technical typeclasses: `[Field 𝕜]`, `[AddCommGroup V]`, `[Module 𝕜 V]`,
  `[AddCommGroup W]`, `[Module 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Linear Map Lemma: given a finite basis `b` of a vector space `V`
over a field `𝕜` indexed by `Fin n` and an arbitrary tuple of target vectors `w : Fin n → W`
in a vector space `W` over `𝕜`, there exists a unique linear map `T : V →ₗ[𝕜] W` such that
`T (b k) = w k` for every `k : Fin n`.
-/
theorem the_linear_map_lemma
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (n : ℕ)
    (b : Module.Basis (Fin n) 𝕜 V)
    (w : Fin n → W) :
    ∃! T : V →ₗ[𝕜] W, ∀ k : Fin n, T (b k) = w k := by
  -- Milestone 1: Construct the linear map via basis contraction.
  let T : V →ₗ[𝕜] W := b.constr 𝕜 w
  refine ⟨T, ?_, ?_⟩
  · -- Milestone 2: Verify preservation of target values on every basis vector.
    intro k
    exact b.constr_basis 𝕜 w k
  · -- Milestone 3: Prove uniqueness by expanding any vector in the basis.
    intro S hS
    ext v
    have h_repr : ∑ k : Fin n, (b.repr v k) • b k = v := b.sum_repr v
    calc
      S v = S (∑ k : Fin n, (b.repr v k) • b k) := by rw [h_repr]
      _ = ∑ k : Fin n, (b.repr v k) • S (b k) := by
            rw [map_sum]
            simp_rw [map_smul]
      _ = ∑ k : Fin n, (b.repr v k) • w k := by
            simp_rw [hS]
      _ = ∑ k : Fin n, (b.repr v k) • T (b k) := by
            dsimp only [T]
            simp_rw [b.constr_basis 𝕜 w]
      _ = T (∑ k : Fin n, (b.repr v k) • b k) := by
            rw [map_sum]
            simp_rw [map_smul]
      _ = T v := by rw [h_repr]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `the_linear_map_lemma` are jointly satisfiable
by a concrete non-degenerate witness over `ℝ`: `V = Fin 2 → ℝ`, `W = ℝ`,
the standard basis of `Fin 2 → ℝ`, and target values `w = ![1, 2]`,
with distinct outputs on the two basis vectors.
-/
lemma the_linear_map_lemma_witness :
    ∃ (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)) (w : Fin 2 → ℝ) (T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      (∀ k : Fin 2, T (b k) = w k) ∧
      b 0 ≠ b 1 ∧
      T (b 0) ≠ T (b 1) := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let w : Fin 2 → ℝ := ![1, 2]
  obtain ⟨T, hT, _⟩ := the_linear_map_lemma 2 b w
  refine ⟨b, w, T, hT, ?_, ?_⟩
  · intro h_eq
    have h0 := congr_fun h_eq 0
    simp [b, Pi.basisFun_apply] at h0
  · rw [hT 0, hT 1]
    norm_num [w]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.the_linear_map_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms the_linear_map_lemma

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.the_linear_map_lemma_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms the_linear_map_lemma_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1
