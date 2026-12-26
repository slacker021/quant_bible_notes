-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 2
# Target: Theorem: Existence of a Basis in Finite-Dimensional Vector Spaces
# Markdown Proof: [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 2.B, Theorem 2.31 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to any `[Field 𝔽]` to state the
  result at the highest valid coordinate-free abstraction. Additional Lean-only
  technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[Module.Finite 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the boundary case where `V` is the zero space (`Subsingleton V`):
the empty list `Fin.elim0 : Fin 0 → V` is linearly independent and spans `V`.
-/
private lemma empty_list_is_basis_of_subsingleton
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    [Subsingleton V] :
    LinearIndependent 𝔽 (Fin.elim0 : Fin 0 → V) ∧
      Submodule.span 𝔽 (Set.range (Fin.elim0 : Fin 0 → V)) = ⊤ := by
  constructor
  · exact linearIndependent_empty_type
  · ext u
    simp [Subsingleton.eq_zero u]

-- Zone 5: Primary Target Theorem
/--
Establishes that every finite-dimensional vector space `V` over a field `𝔽`
possesses a finite basis: a finite list `B : Fin k → V` that is linearly
independent and spans `V`.
-/
theorem existence_of_basis
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V]
    [Module.Finite 𝔽 V] :
    ∃ (k : ℕ) (B : Fin k → V),
      LinearIndependent 𝔽 B ∧ Submodule.span 𝔽 (Set.range B) = ⊤ := by
  -- Boundary case: the zero space is spanned by the empty list.
  by_cases h_sub : Subsingleton V
  · refine ⟨0, Fin.elim0, ?_⟩
    exact @empty_list_is_basis_of_subsingleton 𝔽 _ V _ _ h_sub
  -- General finite-dimensional case: extract a finite spanning set and refine to a basis.
  · obtain ⟨S, h_span_S⟩ := Module.Finite.fg_top (R := 𝔽) (M := V)
    have h_range_subset : (S : Set V) ⊆ (S : Set V) := Set.Subset.rfl
    obtain ⟨t, ht_sub, h_span_t, ht_indep⟩ := exists_linearIndependent 𝔽 (S : Set V)
    have ht_finite : t.Finite := S.finite_toSet.subset ht_sub
    let : Fintype t := ht_finite.fintype
    let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
    let B : Fin (Fintype.card t) → V := fun i => (e i).val
    refine ⟨Fintype.card t, B, ?_, ?_⟩
    · -- Linear independence is preserved under reindexing by the equivalence `e`.
      exact ht_indep.comp e e.injective
    · -- The range of `B` equals `t`, whose span equals `span S = ⊤`.
      have h_range_B : Set.range B = t := by
        ext u
        constructor
        · rintro ⟨i, rfl⟩
          exact (e i).property
        · intro hu
          refine ⟨e.symm ⟨u, hu⟩, ?_⟩
          simp [B]
      rw [h_range_B, h_span_t, h_span_S]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `existence_of_basis` are jointly satisfiable
by the non-trivial finite-dimensional vector space `ℝ²` over `ℝ`, spanned by
the standard basis vectors `(1, 0)` and `(0, 1)`.
-/
lemma existence_of_basis_witness :
    ∃ (k : ℕ) (B : Fin k → (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧
      Module.Finite ℝ (Fin 2 → ℝ) ∧
      LinearIndependent ℝ B ∧
      Submodule.span ℝ (Set.range B) = ⊤ := by
  obtain ⟨k, B, h_indep, h_span⟩ := existence_of_basis ℝ (Fin 2 → ℝ)
  refine ⟨k, B, inferInstance, inferInstance, h_indep, h_span⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.existence_of_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.existence_of_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2
