-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 3
# Target: Theorem: One-Dimensional Direct-Sum Decomposition
# Markdown Proof: [[Proof of One-Dimensional Direct-Sum Decomposition]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3.A / Chapter 2-3 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to any `[Field 𝔽]` to state the
  result at the highest valid coordinate-free abstraction. Additional Lean-only
  technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

-- Zone 5: Primary Target Theorem
/--
Establishes that every finite-dimensional vector space `V` over a field `𝔽`
with `1 ≤ Module.finrank 𝔽 V` decomposes as an internal direct sum of
`Module.finrank 𝔽 V` one-dimensional subspaces `U k = span 𝔽 {b k}` induced
by a basis `b : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V`.
-/
theorem one_dim_direct_sum_decomp
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V]
    [FiniteDimensional 𝔽 V]
    (h_pos : 1 ≤ Module.finrank 𝔽 V) :
    ∃ (U : Fin (Module.finrank 𝔽 V) → Submodule 𝔽 V),
      (∀ k, Module.finrank 𝔽 (U k) = 1) ∧
      DirectSum.IsInternal U := by
  have _ : 0 < Module.finrank 𝔽 V := h_pos
  -- Step 1: Choose a basis of length `n = finrank 𝔽 V` and form `U k = span {b k}`.
  let n : ℕ := Module.finrank 𝔽 V
  let b : Module.Basis (Fin n) 𝔽 V := Module.finBasis 𝔽 V
  let U : Fin n → Submodule 𝔽 V := fun k => Submodule.span 𝔽 {b k}
  refine ⟨U, ?_, ?_⟩
  · -- Step 2: Each `U k` is 1-dimensional because `b k ≠ 0`.
    intro k
    have h_ne : b k ≠ 0 := b.ne_zero k
    have h_indep_k : LinearIndependent 𝔽 (fun _ : Unit => b k) :=
      linearIndependent_unique_iff.mpr h_ne
    have h_span_k : ⊤ ≤ Submodule.span 𝔽 (Set.range (fun _ : Unit => (⟨b k, Submodule.subset_span rfl⟩ : U k))) := by
      rintro ⟨x, hx⟩ _
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      have h_range : Set.range (fun _ : Unit => (⟨b k, Submodule.subset_span rfl⟩ : U k)) =
          {(⟨b k, Submodule.subset_span rfl⟩ : U k)} := by
        ext u; simp
      rw [h_range, Submodule.mem_span_singleton]
      exact ⟨c, rfl⟩
    have h_indep_sub : LinearIndependent 𝔽 (fun _ : Unit => (⟨b k, Submodule.subset_span rfl⟩ : U k)) :=
      h_indep_k.of_comp (U k).subtype
    let bk : Module.Basis Unit 𝔽 (U k) := Module.Basis.mk h_indep_sub h_span_k
    rw [Module.finrank_eq_card_basis bk]
    simp
  · -- Step 3: Verify `V = ⨁ k, U k` via spanning and linear independence.
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · -- Independence follows from linear independence of the basis `b`.
      rw [iSupIndep_def]
      intro i
      rw [disjoint_iff_inf_le]
      intro x hx
      rcases hx with ⟨hx_i, hx_sup⟩
      change x ∈ Submodule.span 𝔽 {b i} at hx_i
      rw [Submodule.mem_span_singleton] at hx_i
      rcases hx_i with ⟨c, rfl⟩
      have h_le : (⨆ (j : Fin n) (_ : j ≠ i), U j) ≤
          Submodule.span 𝔽 (b '' {j : Fin n | j ≠ i}) := by
        refine iSup₂_le ?_
        intro j hj
        refine Submodule.span_le.mpr ?_
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact Submodule.subset_span ⟨j, hj, rfl⟩
      have h_mem_other : c • b i ∈ Submodule.span 𝔽 (b '' {j : Fin n | j ≠ i}) :=
        h_le hx_sup
      have h_indep := b.linearIndependent
      have h_c_zero : c = 0 := by
        by_contra hc
        have h_bi : b i ∈ Submodule.span 𝔽 (b '' {j : Fin n | j ≠ i}) := by
          have := Submodule.smul_mem _ c⁻¹ h_mem_other
          simp [smul_smul, inv_mul_cancel₀ hc] at this
        have h_not : b i ∉ Submodule.span 𝔽 (b '' {j : Fin n | j ≠ i}) := by
          have h := linearIndependent_iff_notMem_span.mp h_indep i
          have h_set : (b '' (Set.univ \ {i} : Set (Fin n))) = (b '' {j : Fin n | j ≠ i}) := by
            congr 1; ext j; simp
          rwa [h_set] at h
        exact h_not h_bi
      simp [h_c_zero]
    · -- Spanning follows from `b.span_eq`.
      have h_eq : (⨆ k : Fin n, U k) = Submodule.span 𝔽 (Set.range b) := by
        apply le_antisymm
        · refine iSup_le ?_
          intro k
          refine Submodule.span_le.mpr ?_
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact Submodule.subset_span ⟨k, rfl⟩
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨k, rfl⟩
          exact Submodule.mem_iSup_of_mem k (Submodule.subset_span rfl)
      rw [h_eq, b.span_eq]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `one_dim_direct_sum_decomp` are jointly
satisfiable by `ℝ²` over `ℝ` (`finrank = 2 ≥ 1`), decomposing into two
one-dimensional subspaces.
-/
lemma one_dim_direct_sum_decomp_witness :
    ∃ (U : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → Submodule ℝ (Fin 2 → ℝ)),
      1 ≤ Module.finrank ℝ (Fin 2 → ℝ) ∧
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      (∀ k, Module.finrank ℝ (U k) = 1) ∧
      DirectSum.IsInternal U := by
  have h_dim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  have h_pos : 1 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
    omega
  obtain ⟨U, h_one, h_int⟩ := one_dim_direct_sum_decomp ℝ (Fin 2 → ℝ) h_pos
  exact ⟨U, h_pos, h_dim, h_one, h_int⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.one_dim_direct_sum_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_dim_direct_sum_decomp

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.one_dim_direct_sum_decomp_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_dim_direct_sum_decomp_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
