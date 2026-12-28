-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 2 - Orthonormal Bases
# Target: Theorem: Full-Length Orthonormal Lists Are Orthonormal Bases
# Markdown Proof: [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.28
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]` encode the scalar field
  `𝔽 ∈ {ℝ, ℂ}` and the finite-dimensional inner product space `V` over `𝔽`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Every orthonormal list of length `n = dim V` in a finite-dimensional inner
product space `V` over `𝕜 ∈ {ℝ, ℂ}` is an orthonormal basis of `V`.
-/
theorem full_length_orthonormal_is_orthonormal_basis
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (n : ℕ)
    (h_dim : Module.finrank 𝕜 V = n)
    (e : Fin n → V)
    (h_on : Orthonormal 𝕜 e) :
    ∃ b : OrthonormalBasis (Fin n) 𝕜 V, ∀ i : Fin n, b i = e i := by
  -- Boundary case (dim V = 0) and general case (dim V = n ≥ 1) share the same
  -- linear-independence and full-dimension basis argument in Lean.
  have h_span : ⊤ ≤ Submodule.span 𝕜 (Set.range e) := by
    cases n with
    | zero =>
      have h_sub : Subsingleton V := by
        exact Module.finrank_zero_iff.mp h_dim
      intro v _
      have hv : v = 0 := Subsingleton.elim v 0
      rw [hv]
      exact Submodule.zero_mem _
    | succ k =>
      have h_lin : LinearIndependent 𝕜 e := h_on.linearIndependent
      have h_card : Fintype.card (Fin (k + 1)) = Module.finrank 𝕜 V := by
        simp [h_dim]
      let b_lin : Module.Basis (Fin (k + 1)) 𝕜 V :=
        basisOfLinearIndependentOfCardEqFinrank h_lin h_card
      have h_eq : Submodule.span 𝕜 (Set.range e) = ⊤ := by
        have hb : Set.range b_lin = Set.range e := by
          ext v
          simp [b_lin, coe_basisOfLinearIndependentOfCardEqFinrank]
        rw [← hb]
        exact b_lin.span_eq
      exact h_eq.ge
  refine ⟨OrthonormalBasis.mk h_on h_span, ?_⟩
  intro i
  simp [OrthonormalBasis.coe_mk]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `full_length_orthonormal_is_orthonormal_basis` are
jointly satisfiable by the standard orthonormal basis of `ℝ²` with `n = 2`.
-/
lemma full_length_orthonormal_is_orthonormal_basis_witness :
    ∃ (e : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      Orthonormal ℝ e ∧
      e 0 ≠ e 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨fun i => b i, ?_, b.orthonormal, ?_⟩
  · simp
  · intro h_eq
    have h_coord : (b 0) 0 = (b 1) 0 := congrArg (fun v => v 0) h_eq
    simp [b, EuclideanSpace.basisFun_apply] at h_coord

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.full_length_orthonormal_is_orthonormal_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_length_orthonormal_is_orthonormal_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.full_length_orthonormal_is_orthonormal_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_length_orthonormal_is_orthonormal_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
