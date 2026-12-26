-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.ElementaryLinearIndependence

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces - Chapter 2
# Target: Criterion for a Basis (Unique Representation)
# Markdown Proof: [[Proof of the Unique Representation Criterion for a Basis]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Proposition 2.28
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `[Field 𝔽]` and vector space
  `[AddCommGroup V] [Module 𝔽 V]`. A basis of `V` is encoded directly as the conjunction
  `LinearIndependent 𝔽 v ∧ Submodule.span 𝔽 (Set.range v) = ⊤`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

open BigOperators
open QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a finite list `v : Fin n → V` is a basis of `V` (linearly independent
and spanning `V`) if and only if every vector `x ∈ V` admits a unique representation as
a linear combination of `v`.
-/
theorem unique_representation_basis_iff
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {n : ℕ}
    (v : Fin n → V) :
    (LinearIndependent 𝔽 v ∧ Submodule.span 𝔽 (Set.range v) = ⊤) ↔
      ∀ x : V, ∃! a : Fin n → 𝔽, ∑ i : Fin n, a i • v i = x := by
  constructor
  · -- Forward direction: a basis guarantees unique representation for every vector in V.
    rintro ⟨h_li, h_span⟩ x
    have hx_mem : x ∈ Submodule.span 𝔽 (Set.range v) := by
      rw [h_span]
      exact Submodule.mem_top
    have h_uniq_span :=
      (proposition_1_unique_repr_iff_linear_independent (𝔽 := 𝔽) v).mp h_li
    exact h_uniq_span x hx_mem
  · -- Converse direction: unique representation in V yields spanning and linear independence.
    intro h_uniq
    -- Milestone 1: Deduce the spanning property from existence of representations.
    have h_span : Submodule.span 𝔽 (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rcases h_uniq x with ⟨a, ha, _⟩
      exact (Submodule.mem_span_range_iff_exists_fun 𝔽).mpr ⟨a, ha⟩
    -- Milestone 2: Deduce linear independence via Proposition 1 (zero representation).
    have h_li : LinearIndependent 𝔽 v := by
      refine (proposition_1_unique_repr_iff_linear_independent (𝔽 := 𝔽) v).mpr ?_
      intro x _
      exact h_uniq x
    exact ⟨h_li, h_span⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the standard basis `![![1, 0], ![0, 1]]` of `ℝ²` provides an explicit
non-degenerate witness satisfying both sides of `unique_representation_basis_iff`.
-/
lemma unique_representation_basis_witness :
    let v : Fin 2 → (Fin 2 → ℝ) := ![![1, 0], ![0, 1]]
    LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      (∀ x : Fin 2 → ℝ, ∃! a : Fin 2 → ℝ, ∑ i : Fin 2, a i • v i = x) ∧
      ∃ x y : Fin 2 → ℝ, x ≠ y := by
  let v : Fin 2 → (Fin 2 → ℝ) := ![![1, 0], ![0, 1]]
  have h_uniq : ∀ x : Fin 2 → ℝ, ∃! a : Fin 2 → ℝ, ∑ i : Fin 2, a i • v i = x := by
    intro x
    refine ⟨x, ?_, ?_⟩
    · funext j
      fin_cases j <;> simp [v, Fin.sum_univ_two]
    · intro b hb
      funext j
      have hj := congrFun hb j
      fin_cases j <;> simpa [v, Fin.sum_univ_two] using hj
  have h_basis : LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = ⊤ :=
    (unique_representation_basis_iff v).mpr h_uniq
  refine ⟨h_basis.1, h_basis.2, h_uniq, ![1, 0], ![0, 1], ?_⟩
  intro h_eq
  have h0 := congrFun h_eq 0
  norm_num at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.unique_representation_basis_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_representation_basis_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.unique_representation_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_representation_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2
