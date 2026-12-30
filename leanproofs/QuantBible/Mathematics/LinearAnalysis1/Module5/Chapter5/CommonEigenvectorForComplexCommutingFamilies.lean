-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceOfEigenvaluesComplex
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter5.SubspaceInvarianceUnderCommutingOperators

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 5 - Commuting Operators
# Target: Theorem: Common Eigenvector for Complex Commuting Families (Pairwise Case)
# Markdown Proof: [[Proof of Common Eigenvector for Complex Commuting Families]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 for the
  pairwise case. Additional Lean-only technical typeclasses:
  `[AddCommGroup V]`, `[Module ℂ V]`, `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter5

-- Zone 5: Primary Target Theorem
/--
Every pair of commuting operators on a finite-dimensional nonzero complex vector space
admits a common nonzero eigenvector.
-/
theorem common_eigenvector_complex_pair
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (h_dim : 1 ≤ Module.finrank ℂ V)
    {S T : V →ₗ[ℂ] V}
    (h_comm : S * T = T * S) :
    ∃ (v : V) (α β : ℂ), v ≠ 0 ∧ S v = α • v ∧ T v = β • v := by
  -- Step 1: Extract an eigenvalue α of S on V.
  obtain ⟨α, u, hu_ne, hu_eig⟩ :=
    QuantBible.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_complex h_dim S
  -- Step 2: Form the nonzero eigenspace E(α, S), which is T-invariant.
  let E : Submodule ℂ V := Module.End.eigenspace S α
  have hE_inv : ∀ w ∈ E, T w ∈ E :=
    (subspace_invariance_under_commuting_operators h_comm α 0).1
  have hE_dim : 1 ≤ Module.finrank ℂ E := by
    have hu_mem : u ∈ E := Module.End.mem_eigenspace_iff.mpr hu_eig
    have h_ne_bot : E ≠ ⊥ := by
      intro h_bot
      rw [h_bot] at hu_mem
      exact hu_ne hu_mem
    have h_pos : 0 < Module.finrank ℂ E :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, hu_mem⟩, by
        intro h_zero
        exact hu_ne (congr_arg Subtype.val h_zero)⟩
    omega
  -- Step 3: Restrict T to E and extract an eigenvalue β with nonzero eigenvector in E.
  let T_E : E →ₗ[ℂ] E :=
    { toFun := fun w => ⟨T w.1, hE_inv w.1 w.2⟩
      map_add' := by intro x y; ext; simp
      map_smul' := by intro c x; ext; simp }
  obtain ⟨β, w, hw_ne, hw_eig⟩ :=
    QuantBible.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_complex hE_dim T_E
  refine ⟨w.1, α, β, ?_, ?_, ?_⟩
  · intro h_zero
    exact hw_ne (Subtype.ext h_zero)
  · exact Module.End.mem_eigenspace_iff.mp w.2
  · exact congr_arg Subtype.val hw_eig

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem's hypotheses are jointly satisfiable on `ℂ`.
-/
lemma common_eigenvector_complex_pair_witness :
    1 ≤ Module.finrank ℂ ℂ ∧
    ∃ (S T : ℂ →ₗ[ℂ] ℂ) (v : ℂ) (α β : ℂ),
      S * T = T * S ∧ v ≠ 0 ∧ S v = α • v ∧ T v = β • v := by
  refine ⟨by simp, (2 : ℂ) • LinearMap.id, (3 : ℂ) • LinearMap.id, 1, 2, 3, ?_, one_ne_zero, ?_, ?_⟩
  · ext v; simp; ring
  · simp
  · simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.common_eigenvector_complex_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms common_eigenvector_complex_pair

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.common_eigenvector_complex_pair_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms common_eigenvector_complex_pair_witness

end QuantBible.LinearAnalysis1.Module5.Chapter5
