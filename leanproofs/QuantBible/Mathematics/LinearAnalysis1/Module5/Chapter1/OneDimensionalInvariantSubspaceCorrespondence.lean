-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 1 - Invariant Subspaces
# Target: Proposition: One-Dimensional Invariant Subspace Correspondence
# Markdown Proof: [[Proof of One-Dimensional Invariant Subspace Correspondence]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5,
  Proposition 5.4 / Result 5.6 (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary field `𝔽` (generalizing `𝔽 ∈ {ℝ, ℂ}`).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

-- Zone 4: Private Helper Lemmas
/--
Shows that a singleton span of a nonzero vector has dimension one.
-/
private lemma finrank_span_singleton_of_ne_zero
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {v : V} (h_ne : v ≠ 0) :
    Module.finrank 𝔽 (Submodule.span 𝔽 {v}) = 1 := by
  exact finrank_span_singleton h_ne

-- Zone 5: Primary Target Theorems
/--
Part 1: For a linear operator `T` on a vector space `V` over a field `𝔽` and a nonzero vector
`v : V`, the one-dimensional subspace `span {v}` is `T`-invariant if and only if `v` is an
eigenvector of `T` (that is, there exists a scalar `μ : 𝔽` with `T v = μ • v`).
-/
theorem span_invariant_iff_eigenvector
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (v : V)
    (h_ne : v ≠ 0) :
    Submodule.map T (Submodule.span 𝔽 {v}) ≤ Submodule.span 𝔽 {v} ↔
      ∃ μ : 𝔽, T v = μ • v := by
  have _ : v ≠ 0 := h_ne
  constructor
  · -- Forward direction: invariance of span {v} implies Tv ∈ span {v}.
    intro h_inv
    have hv_mem : v ∈ Submodule.span 𝔽 {v} := Submodule.subset_span (Set.mem_singleton v)
    have hTv_mem : T v ∈ Submodule.span 𝔽 {v} := h_inv ⟨v, hv_mem, rfl⟩
    rw [Submodule.mem_span_singleton] at hTv_mem
    obtain ⟨μ, hμ⟩ := hTv_mem
    exact ⟨μ, hμ.symm⟩
  · -- Converse direction: Tv = μ • v implies T maps span {v} into span {v}.
    rintro ⟨μ, hμ⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hu
    rw [Submodule.mem_span_singleton]
    obtain ⟨c, rfl⟩ := hu
    refine ⟨c * μ, ?_⟩
    calc
      (c * μ) • v = c • (μ • v) := mul_smul c μ v
      _ = c • T v := by rw [← hμ]
      _ = T (c • v) := by rw [map_smul]

/--
Part 2: A linear operator `T` on a vector space `V` over a field `𝔽` has an eigenvalue if and
only if `V` admits a one-dimensional `T`-invariant subspace.
-/
theorem has_eigenvalue_iff_exists_one_dim_invariant_subspace
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    (∃ μ : 𝔽, ∃ v : V, v ≠ 0 ∧ T v = μ • v) ↔
      ∃ U : Submodule 𝔽 V, Module.finrank 𝔽 U = 1 ∧ Submodule.map T U ≤ U := by
  constructor
  · -- Forward direction: an eigenvector spans a one-dimensional T-invariant subspace.
    rintro ⟨μ, v, h_ne, h_eig⟩
    refine ⟨Submodule.span 𝔽 {v}, finrank_span_singleton_of_ne_zero h_ne, ?_⟩
    exact (span_invariant_iff_eigenvector T v h_ne).mpr ⟨μ, h_eig⟩
  · -- Converse direction: a one-dimensional T-invariant subspace has a nonzero basis vector.
    rintro ⟨U, h_dim, h_inv⟩
    have h_exists_v : ∃ v : V, v ≠ 0 ∧ U = Submodule.span 𝔽 {v} := by
      rw [finrank_eq_one_iff'] at h_dim
      obtain ⟨⟨v, hv_mem⟩, hv_ne, hv_span⟩ := h_dim
      refine ⟨v, ?_, ?_⟩
      · intro hv0
        apply hv_ne
        exact Subtype.ext hv0
      · apply le_antisymm
        · intro u hu
          obtain ⟨c, hc⟩ := hv_span ⟨u, hu⟩
          rw [Submodule.mem_span_singleton]
          exact ⟨c, congrArg Subtype.val hc⟩
        · rw [Submodule.span_le]
          rintro x rfl
          exact hv_mem
    obtain ⟨v, h_ne, hU_eq⟩ := h_exists_v
    have h_span_inv : Submodule.map T (Submodule.span 𝔽 {v}) ≤ Submodule.span 𝔽 {v} := by
      simpa [← hU_eq] using h_inv
    obtain ⟨μ, hμ⟩ := (span_invariant_iff_eigenvector T v h_ne).mp h_span_inv
    exact ⟨μ, v, h_ne, hμ⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of both parts are jointly satisfiable on `ℝ²` via the diagonal
operator `T(x₀, x₁) = (3x₀, x₁)` and the nonzero eigenvector `v = (1, 0)`.
-/
lemma one_dimensional_invariant_subspace_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
      v ≠ 0 ∧
      T v = (3 : ℝ) • v ∧
      Module.finrank ℝ (Submodule.span ℝ {v}) = 1 ∧
      Submodule.map T (Submodule.span ℝ {v}) ≤ Submodule.span ℝ {v} := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then 3 * x 0 else x 1
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp
        ring }
  let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have h_at_0 := congrFun h0 0
    simp [v] at h_at_0
  have hTv : T v = (3 : ℝ) • v := by
    ext i
    fin_cases i <;> simp [T, v]
  have h_dim : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 :=
    finrank_span_singleton_of_ne_zero hv_ne
  have h_inv : Submodule.map T (Submodule.span ℝ {v}) ≤ Submodule.span ℝ {v} :=
    (span_invariant_iff_eigenvector T v hv_ne).mpr ⟨3, hTv⟩
  exact ⟨T, v, hv_ne, hTv, h_dim, h_inv⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.span_invariant_iff_eigenvector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms span_invariant_iff_eigenvector

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.has_eigenvalue_iff_exists_one_dim_invariant_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms has_eigenvalue_iff_exists_one_dim_invariant_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.one_dimensional_invariant_subspace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_dimensional_invariant_subspace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
