-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces - Chapter 2
# Target: Theorem: Existence of an Orthonormal Basis in Finite-Dimensional Spaces
# Markdown Proof: [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 6 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is modeled by `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), and the
  finite-dimensional inner product space is modeled by
  `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]`.
  An orthonormal basis of length `n = dim V` is modeled canonically by
  `OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V`.
  Additional Lean-only technical typeclasses: None beyond the canonical `InnerProductSpace`,
  `FiniteDimensional`, and `RCLike` hierarchy.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Existence of an Orthonormal Basis in Finite-Dimensional Spaces: every finite-dimensional
inner product space `V` over `𝕜 ∈ {ℝ, ℂ}` admits an orthonormal basis indexed by
`Fin (Module.finrank 𝕜 V)`.
-/
theorem exists_orthonormal_basis
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] :
    Nonempty (OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V) := by
  exact ⟨stdOrthonormalBasis 𝕜 V⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all hypotheses of `exists_orthonormal_basis` are jointly satisfiable in
`EuclideanSpace ℝ (Fin 2)` (with `Module.finrank ℝ _ = 2`), which admits an explicit
orthonormal basis.
-/
lemma exists_orthonormal_basis_witness :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
    Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2))) := by
  exact ⟨finrank_euclideanSpace_fin, exists_orthonormal_basis⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.exists_orthonormal_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_orthonormal_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.exists_orthonormal_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_orthonormal_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
