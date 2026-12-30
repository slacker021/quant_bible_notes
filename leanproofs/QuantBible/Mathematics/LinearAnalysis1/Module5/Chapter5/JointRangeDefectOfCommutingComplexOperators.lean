-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter5.CommonEigenvectorForComplexCommutingFamilies
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter5.MatrixAndDualEquivalenceOfCommutativity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 5 - Commuting Operators
# Target: Corollary: Joint Range Defect of Commuting Complex Operators
# Markdown Proof: [[Proof of Joint Range Defect of Commuting Complex Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses:
  `[AddCommGroup V]`, `[Module ℂ V]`, `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter5

-- Zone 5: Primary Target Corollary
/--
For any two commuting operators `S, T` on a finite-dimensional nonzero complex vector space,
there exist scalars `α, μ : ℂ` such that `range(S - αI) + range(T - μI) ≠ V`.
-/
theorem joint_range_defect_of_commuting_complex_operators
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (h_dim : 1 ≤ Module.finrank ℂ V)
    {S T : V →ₗ[ℂ] V}
    (h_comm : S * T = T * S) :
    ∃ (α μ : ℂ),
      LinearMap.range (S - α • LinearMap.id) ⊔ LinearMap.range (T - μ • LinearMap.id) ≠ ⊤ := by
  -- Step 1: Dualize the commuting pair.
  have h_dual_comm : S.dualMap * T.dualMap = T.dualMap * S.dualMap := by
    let b := Module.finBasis ℂ V
    exact (matrix_and_dual_equivalence_of_commutativity b S T).2.mp h_comm
  -- Step 2: Match the dimension of the dual space V'.
  have h_dual_dim : 1 ≤ Module.finrank ℂ (Module.Dual ℂ V) := by
    rw [Subspace.dual_finrank_eq]
    exact h_dim
  -- Step 3: Extract a common nonzero eigenvector φ ∈ V' of S' and T'.
  obtain ⟨φ, α, μ, hφ_ne, hφ_S, hφ_T⟩ :=
    common_eigenvector_complex_pair h_dual_dim h_dual_comm
  refine ⟨α, μ, ?_⟩
  intro h_top
  -- Step 4: φ vanishes on both ranges, hence on all of V, contradicting φ ≠ 0.
  apply hφ_ne
  ext v
  have hv_mem : v ∈ LinearMap.range (S - α • LinearMap.id) ⊔
      LinearMap.range (T - μ • LinearMap.id) := by
    rw [h_top]
    trivial
  rw [Submodule.mem_sup] at hv_mem
  obtain ⟨u₁, ⟨x₁, rfl⟩, u₂, ⟨x₂, rfl⟩, rfl⟩ := hv_mem
  have h1 : φ (S x₁) = α * φ x₁ := by
    have h_eq := congr_arg (fun f : Module.Dual ℂ V => f x₁) hφ_S
    simpa [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] using h_eq
  have h2 : φ (T x₂) = μ * φ x₂ := by
    have h_eq := congr_arg (fun f : Module.Dual ℂ V => f x₂) hφ_T
    simpa [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] using h_eq
  simp [map_add, map_sub, map_smul, h1, h2]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the corollary's hypotheses are jointly satisfiable on `ℂ`.
-/
lemma joint_range_defect_witness :
    1 ≤ Module.finrank ℂ ℂ ∧
    ∃ (S T : ℂ →ₗ[ℂ] ℂ) (α μ : ℂ),
      S * T = T * S ∧
      LinearMap.range (S - α • LinearMap.id) ⊔ LinearMap.range (T - μ • LinearMap.id) ≠ ⊤ := by
  refine ⟨by simp, (2 : ℂ) • LinearMap.id, (3 : ℂ) • LinearMap.id, 2, 3, ?_, ?_⟩
  · ext v; simp; ring
  · have h_sub_S : (2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) - (2 : ℂ) • LinearMap.id = 0 := sub_self _
    have h_sub_T : (3 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) - (3 : ℂ) • LinearMap.id = 0 := sub_self _
    rw [h_sub_S, h_sub_T, LinearMap.range_zero, sup_bot_eq]
    intro h_bot
    have h1 : (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) := by rw [h_bot]; trivial
    exact one_ne_zero h1

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.joint_range_defect_of_commuting_complex_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms joint_range_defect_of_commuting_complex_operators

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.joint_range_defect_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms joint_range_defect_witness

end QuantBible.LinearAnalysis1.Module5.Chapter5
