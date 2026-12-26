import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces (Chapter 2)
# Target: Basis Preservation under Partial-Sum Transformations
# Markdown Proof: [[Proof of Basis Preservation under Partial-Sum Transformations]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Chapter 2 (Bases)
# Signature Fidelity Note: Generalizes the scalar field from ℝ or ℂ to an arbitrary
  `[Field 𝔽]` and uses the canonical `partialSum` definition from Chapter 1.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter2.BasisPartialSumPreservation

open QuantBible.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a finite list of vectors `v : Fin m → V` (with `m ≥ 1`) is a basis of `V`
if and only if its partial-sum transformation `partialSum v` is a basis of `V`.
-/
theorem basis_partialSum_iff
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (hm : 1 ≤ m)
    (v : Fin m → V) :
    (LinearIndependent 𝔽 v ∧ Submodule.span 𝔽 (Set.range v) = ⊤) ↔
    (LinearIndependent 𝔽 (partialSum v) ∧ Submodule.span 𝔽 (Set.range (partialSum v)) = ⊤) := by
  by_cases hm1 : m = 1
  · -- Boundary Case (m = 1): `partialSum v = v` identically.
    subst hm1
    have h_eq : partialSum v = v := by
      ext k
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hk]
      exact partialSum_zero v (by omega)
    rw [h_eq]
  · -- General Case (m ≥ 2): Apply invariance of span and linear independence.
    have _ : 2 ≤ m := by omega
    have h_span :
        Submodule.span 𝔽 (Set.range (partialSum v)) = Submodule.span 𝔽 (Set.range v) :=
      span_partialSum_eq v
    have h_lin :
        LinearIndependent 𝔽 (partialSum v) ↔ LinearIndependent 𝔽 v :=
      linearIndependent_partialSum_iff v
    rw [h_span, h_lin]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `basis_partialSum_iff` are jointly satisfiable on
`V = 𝔽 × 𝔽` with `m = 2`, `v₁ = (1, 0)`, and `v₂ = (0, 1)`, where both `v` and
`partialSum v` form bases of `𝔽 × 𝔽`.
-/
lemma basis_partialSum_witness
    {𝔽 : Type*} [Field 𝔽] :
    let v : Fin 2 → 𝔽 × 𝔽 := witnessVec (𝔽 := 𝔽)
    1 ≤ 2 ∧
    (LinearIndependent 𝔽 v ∧ Submodule.span 𝔽 (Set.range v) = ⊤) ∧
    (LinearIndependent 𝔽 (partialSum v) ∧ Submodule.span 𝔽 (Set.range (partialSum v)) = ⊤) := by
  intro v
  have h_lin_v : LinearIndependent 𝔽 v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h_eval : a 0 = 0 ∧ a 1 = 0 := by
      simpa [v, witnessVec, Fin.sum_univ_two] using ha
    intro i
    fin_cases i
    · exact h_eval.1
    · exact h_eval.2
  have h_span_v : Submodule.span 𝔽 (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have h_comb : (x, y) = x • v ⟨0, by omega⟩ + y • v ⟨1, by omega⟩ := by
      simp [v, witnessVec]
    rw [h_comb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ x (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
      (Submodule.smul_mem _ y (Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩))
  have h_basis_v : LinearIndependent 𝔽 v ∧ Submodule.span 𝔽 (Set.range v) = ⊤ :=
    ⟨h_lin_v, h_span_v⟩
  exact ⟨by omega, h_basis_v, (basis_partialSum_iff (by omega) v).mp h_basis_v⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.BasisPartialSumPreservation.basis_partialSum_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_partialSum_iff

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.BasisPartialSumPreservation.basis_partialSum_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_partialSum_witness

end QuantBible.LinearAnalysis1.Module2.Chapter2.BasisPartialSumPreservation
