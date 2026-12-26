-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 1 - Formal Vector Spaces
# Chapter: Chapter 3
# Target: Theorem: Subspace Criterion
# Markdown Proof: [[Proof of the Subspace Criterion]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 1.34
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field 𝔽]` generalizes the scalar field
  beyond `{ℝ, ℂ}`, and `[AddCommGroup V] [Module 𝔽 V]` encode the ambient vector space
  over `𝔽` using canonical Mathlib structures.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the subspace criterion: a subset `U` of a vector space `V` over a
field `𝔽` is the underlying set of a subspace if and only if `U` contains the
additive identity and is closed under vector addition and scalar multiplication.
-/
theorem subspace_criterion
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U : Set V) :
    (∃ S : Submodule 𝔽 V, (S : Set V) = U) ↔
      ((0 : V) ∈ U ∧
        (∀ u ∈ U, ∀ w ∈ U, u + w ∈ U) ∧
        (∀ (a : 𝔽), ∀ u ∈ U, a • u ∈ U)) := by
  constructor
  · -- Forward direction: a subspace inherits zero and closure under both operations.
    rintro ⟨S, hS⟩
    have h_zero : (0 : V) ∈ U := by
      rw [← hS]
      exact S.zero_mem
    have h_add : ∀ u ∈ U, ∀ w ∈ U, u + w ∈ U := by
      intro u hu w hw
      rw [← hS] at hu hw ⊢
      exact S.add_mem hu hw
    have h_smul : ∀ (a : 𝔽), ∀ u ∈ U, a • u ∈ U := by
      intro a u hu
      rw [← hS] at hu ⊢
      exact S.smul_mem a hu
    exact ⟨h_zero, h_add, h_smul⟩
  · -- Reverse direction: zero and closure assemble a canonical `Submodule 𝔽 V`.
    rintro ⟨h_zero, h_add, h_smul⟩
    have h_neg : ∀ u ∈ U, -u ∈ U := by
      intro u hu
      have h_eq : -u = (-1 : 𝔽) • u := (neg_one_smul 𝔽 u).symm
      rw [h_eq]
      exact h_smul (-1) u hu
    let S : Submodule 𝔽 V :=
      { carrier := U
        zero_mem' := h_zero
        add_mem' := by
          intro u w hu hw
          exact h_add u hu w hw
        smul_mem' := by
          intro a u hu
          exact h_smul a u hu }
    exact ⟨S, rfl⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the three subspace criterion hypotheses are jointly satisfiable
by the non-degenerate choice `U = V = ℝ` over `ℝ`.
-/
lemma subspace_criterion_witness :
    ∃ (U : Set ℝ),
      (0 : ℝ) ∈ U ∧
      (∀ u ∈ U, ∀ w ∈ U, u + w ∈ U) ∧
      (∀ (a : ℝ), ∀ u ∈ U, a • u ∈ U) ∧
      U.Nonempty ∧
      (∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂) := by
  refine ⟨Set.univ, trivial, ?_, ?_, ⟨0, trivial⟩, ⟨0, trivial, 1, trivial, by norm_num⟩⟩
  · intro u _ w _
    trivial
  · intro a u _
    trivial

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_criterion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_criterion_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3
