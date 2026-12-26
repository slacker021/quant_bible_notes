-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics — Linear Analysis 1 (Module 1: Formal Vector Spaces)
# Chapter: Chapter 2
# Target: Proposition 1 & Proposition 2: Uniqueness of Additive Identity and Inverses
# Markdown Proof: [[Proof of Uniqueness of Additive Identity and Inverses]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 1.26–1.27
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown proof quantifies over a scalar field `𝔽 ∈ {ℝ, ℂ}` and a vector space `V` over `𝔽`.
  Here the Lean declarations generalize cleanly to any field `𝔽` and any vector space
  `[AddCommGroup V] [Module 𝔽 V]`.
  For the uniqueness statements themselves, the additive identities `z₁, z₂` and additive inverses
  `w₁, w₂` are passed explicitly with their defining equations as atomic `Prop` hypotheses.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2

section Proposition1

/--
Proves that any two additive identities `z₁` and `z₂` of a vector space `V` over a field `𝔽`
are equal, establishing the uniqueness of the additive identity.
-/
theorem unique_additive_identity
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (z₁ z₂ : V)
    (h_z₁ : ∀ v : V, v + z₁ = v)
    (h_z₂ : ∀ v : V, v + z₂ = v) :
    z₂ = z₁ := by
  -- Milestone 1: Apply identity of `z₁` at `z₂`, commutativity, and identity of `z₂` at `z₁`.
  calc
    z₂ = z₂ + z₁ := (h_z₁ z₂).symm
    _ = z₁ + z₂ := add_comm z₂ z₁
    _ = z₁ := h_z₂ z₁

/--
Certifies that the hypotheses of `unique_additive_identity` are jointly satisfiable by the
non-degenerate real vector space `ℝ` over `ℝ`.
-/
lemma unique_additive_identity_witness :
    ∃ (z₁ z₂ : ℝ),
      (∀ v : ℝ, v + z₁ = v) ∧
      (∀ v : ℝ, v + z₂ = v) ∧
      (∃ v₁ v₂ : ℝ, v₁ ≠ v₂) := by
  refine ⟨0, 0, ?_, ?_, 0, 1, by norm_num⟩
  · intro v
    exact add_zero v
  · intro v
    exact add_zero v

end Proposition1

section Proposition2

/--
Proves that for any vector `v` in a vector space `V` over a field `𝔽`, any two additive
inverses `w₁` and `w₂` of `v` are equal, establishing the uniqueness of additive inverses.
-/
theorem unique_additive_inverse
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (z : V)
    (h_z : ∀ x : V, x + z = x)
    (v w₁ w₂ : V)
    (h_w₁ : v + w₁ = z)
    (h_w₂ : v + w₂ = z) :
    w₁ = w₂ := by
  -- Milestone 1: Derive `w₁ + v = z` using commutativity of vector addition.
  have h_w₁_comm : w₁ + v = z := by
    rw [add_comm, h_w₁]
  -- Milestone 2: Chain identity, substitution, associativity, commutativity, and identity.
  calc
    w₁ = w₁ + z := (h_z w₁).symm
    _ = w₁ + (v + w₂) := by rw [← h_w₂]
    _ = (w₁ + v) + w₂ := (add_assoc w₁ v w₂).symm
    _ = z + w₂ := by rw [h_w₁_comm]
    _ = w₂ + z := add_comm z w₂
    _ = w₂ := h_z w₂

/--
Certifies that the hypotheses of `unique_additive_inverse` are jointly satisfiable by the
non-degenerate real vector space `ℝ` over `ℝ` with a non-zero vector `v = 1`.
-/
lemma unique_additive_inverse_witness :
    ∃ (z v w₁ w₂ : ℝ),
      (∀ x : ℝ, x + z = x) ∧
      v + w₁ = z ∧
      v + w₂ = z ∧
      v ≠ z := by
  refine ⟨0, 1, -1, -1, ?_, by norm_num, by norm_num, by norm_num⟩
  intro x
  exact add_zero x

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.unique_additive_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_additive_identity

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.unique_additive_identity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_additive_identity_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.unique_additive_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_additive_inverse

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.unique_additive_inverse_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_additive_inverse_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2
