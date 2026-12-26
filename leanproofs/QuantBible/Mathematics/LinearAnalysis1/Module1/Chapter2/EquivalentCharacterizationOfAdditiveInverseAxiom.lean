-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Field.Defs
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Chapter 2 - Formal Vector Spaces
# Target: Proposition: Equivalent Characterization of Additive Inverse Axiom
# Markdown Proof: [[Proof of Equivalent Characterization of Additive Inverse Axiom]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Sec. 1B
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ/ℂ to any `[Field 𝔽]`, which includes both ℝ and ℂ
  as instances. The vector space operations `+`, `•`, and `zero_V` are supplied atomically
  rather than via a bundled `AddCommGroup` / `Module` typeclass so that the two candidate
  axiom systems can be compared directly.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[Add V]`, `[SMul 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that, given the shared vector space axioms (commutativity and associativity of
addition, existence of an additive identity, multiplicative identity law, associativity of
scalar multiplication, and both distributive laws), the additive inverse axiom is logically
equivalent to the condition `0 • v = 0_V` for every vector `v`.
-/
theorem equivalent_characterization_of_additive_inverse_axiom
    {𝔽 V : Type*}
    [Field 𝔽]
    [Add V]
    [SMul 𝔽 V]
    (zero_V : V)
    (_h_add_comm : ∀ u v : V, u + v = v + u)
    (h_add_assoc : ∀ u v w : V, (u + v) + w = u + (v + w))
    (h_add_zero : ∀ v : V, v + zero_V = v)
    (h_one_smul : ∀ v : V, (1 : 𝔽) • v = v)
    (_h_mul_smul : ∀ (a b : 𝔽) (v : V), (a * b) • v = a • (b • v))
    (_h_smul_add : ∀ (a : 𝔽) (u v : V), a • (u + v) = a • u + a • v)
    (h_add_smul : ∀ (a b : 𝔽) (v : V), (a + b) • v = a • v + b • v) :
    (∀ v : V, ∃ w : V, v + w = zero_V) ↔ (∀ v : V, (0 : 𝔽) • v = zero_V) := by
  constructor
  · -- Forward direction: standard additive inverse axiom implies `0 • v = zero_V`.
    intro h_add_inv v
    obtain ⟨w, hw⟩ := h_add_inv ((0 : 𝔽) • v)
    -- Milestone 1: Expand `0 • v` using `0 + 0 = 0` and scalar distributivity.
    have h_dup : (0 : 𝔽) • v = (0 : 𝔽) • v + (0 : 𝔽) • v := by
      calc
        (0 : 𝔽) • v = ((0 : 𝔽) + (0 : 𝔽)) • v := by rw [add_zero]
        _ = (0 : 𝔽) • v + (0 : 𝔽) • v := h_add_smul 0 0 v
    -- Milestone 2: Cancel `(0 : 𝔽) • v` via the inverse `w`.
    calc
      (0 : 𝔽) • v = (0 : 𝔽) • v + zero_V := (h_add_zero ((0 : 𝔽) • v)).symm
      _ = (0 : 𝔽) • v + ((0 : 𝔽) • v + w) := by rw [← hw]
      _ = ((0 : 𝔽) • v + (0 : 𝔽) • v) + w := (h_add_assoc _ _ _).symm
      _ = (0 : 𝔽) • v + w := by rw [← h_dup]
      _ = zero_V := hw
  · -- Converse direction: `0 • v = zero_V` implies every vector has an additive inverse.
    intro h_zero_smul v
    refine ⟨(-1 : 𝔽) • v, ?_⟩
    -- Milestone 3: Combine `1 • v` and `(-1) • v` using scalar distributivity.
    calc
      v + (-1 : 𝔽) • v = (1 : 𝔽) • v + (-1 : 𝔽) • v := by rw [h_one_smul v]
      _ = ((1 : 𝔽) + (-1 : 𝔽)) • v := (h_add_smul 1 (-1) v).symm
      _ = (0 : 𝔽) • v := by rw [add_neg_cancel]
      _ = zero_V := h_zero_smul v

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the shared axioms and both equivalent conditions are jointly satisfiable on a
non-empty, non-degenerate vector space, witnessed by `ℝ` over `ℝ`.
-/
lemma equivalent_characterization_of_additive_inverse_axiom_witness :
    (∀ u v : ℝ, u + v = v + u) ∧
    (∀ u v w : ℝ, (u + v) + w = u + (v + w)) ∧
    (∀ v : ℝ, v + (0 : ℝ) = v) ∧
    (∀ v : ℝ, (1 : ℝ) • v = v) ∧
    (∀ (a b : ℝ) (v : ℝ), (a * b) • v = a • (b • v)) ∧
    (∀ (a : ℝ) (u v : ℝ), a • (u + v) = a • u + a • v) ∧
    (∀ (a b : ℝ) (v : ℝ), (a + b) • v = a • v + b • v) ∧
    (∀ v : ℝ, ∃ w : ℝ, v + w = (0 : ℝ)) ∧
    (∀ v : ℝ, (0 : ℝ) • v = (0 : ℝ)) ∧
    (∃ u v : ℝ, u ≠ v) := by
  refine ⟨add_comm, add_assoc, add_zero, one_smul ℝ, mul_smul, smul_add, add_mul, ?_, ?_, ?_⟩
  · intro v
    exact ⟨-v, add_neg_cancel v⟩
  · intro v
    exact zero_smul ℝ v
  · exact ⟨0, 1, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.equivalent_characterization_of_additive_inverse_axiom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterization_of_additive_inverse_axiom

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.equivalent_characterization_of_additive_inverse_axiom_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterization_of_additive_inverse_axiom_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2
