import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 1 - Formal Vector Spaces
# Chapter: Chapter 3 - Subspaces
# Target: Propositions 1–5: Algebraic Properties of Subspace Addition
# Markdown Proof: [[Proof of Algebraic Properties of Subspace Addition]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, 1C, Prop. 1.39
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝔽 ∈ {ℝ, ℂ}` is generalized to an arbitrary field `[Field 𝔽]`.
  In Mathlib, subspaces of `V` over `𝔽` are represented by `Submodule 𝔽 V`,
  subspace addition is represented by the lattice supremum `⊔`, and the zero
  subspace `{0_V}` is represented by `⊥`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 1: Targeted Imports (placed above the module docstring as required by Lean 4)

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3

variable {𝔽 : Type*} [Field 𝔽] {V : Type*} [AddCommGroup V] [Module 𝔽 V]

section Proposition1

-- Zone 5: Primary Target Theorem
/--
Establishes idempotence of subspace addition: for every subspace `U` of `V`,
`U ⊔ U = U`.
-/
theorem subspace_add_self
    (U : Submodule 𝔽 V) :
    U ⊔ U = U := by
  -- Milestone 1: Establish `U ⊔ U ≤ U` using closure of `U` under addition.
  have h_le : U ⊔ U ≤ U := sup_le le_rfl le_rfl
  -- Milestone 2: Establish `U ≤ U ⊔ U` by writing `u = u + 0`.
  have h_ge : U ≤ U ⊔ U := le_sup_left
  exact le_antisymm h_le h_ge

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that Proposition 1 is satisfied non-vacuously on a non-trivial
vector space with a non-zero subspace.
-/
lemma subspace_add_self_witness :
    ∃ (U : Submodule ℝ ℝ),
      U ≠ ⊥ ∧ U ⊔ U = U := by
  refine ⟨⊤, top_ne_bot, subspace_add_self ⊤⟩

end Proposition1

section Proposition2

/--
Establishes commutativity of subspace addition: for all subspaces `U` and `W`
of `V`, `U ⊔ W = W ⊔ U`.
-/
theorem subspace_add_comm
    (U W : Submodule 𝔽 V) :
    U ⊔ W = W ⊔ U := by
  have h_incl : ∀ (A B : Submodule 𝔽 V), A ⊔ B ≤ B ⊔ A :=
    fun _ _ => sup_le le_sup_right le_sup_left
  exact le_antisymm (h_incl U W) (h_incl W U)

/--
Certifies that Proposition 2 is satisfied non-vacuously with distinct subspaces.
-/
lemma subspace_add_comm_witness :
    ∃ (U W : Submodule ℝ ℝ),
      U ≠ W ∧ U ⊔ W = W ⊔ U := by
  refine ⟨⊤, ⊥, top_ne_bot, subspace_add_comm ⊤ ⊥⟩

end Proposition2

section Proposition3

/--
Establishes associativity of subspace addition: for all subspaces `V₁`, `V₂`,
and `V₃` of `V`, `(V₁ ⊔ V₂) ⊔ V₃ = V₁ ⊔ (V₂ ⊔ V₃)`.
-/
theorem subspace_add_assoc
    (V₁ V₂ V₃ : Submodule 𝔽 V) :
    (V₁ ⊔ V₂) ⊔ V₃ = V₁ ⊔ (V₂ ⊔ V₃) := by
  -- Milestone 1: Establish `(V₁ ⊔ V₂) ⊔ V₃ ≤ V₁ ⊔ (V₂ ⊔ V₃)`.
  have h_le : (V₁ ⊔ V₂) ⊔ V₃ ≤ V₁ ⊔ (V₂ ⊔ V₃) :=
    sup_le
      (sup_le le_sup_left (le_sup_of_le_right le_sup_left))
      (le_sup_of_le_right le_sup_right)
  -- Milestone 2: Establish `V₁ ⊔ (V₂ ⊔ V₃) ≤ (V₁ ⊔ V₂) ⊔ V₃`.
  have h_ge : V₁ ⊔ (V₂ ⊔ V₃) ≤ (V₁ ⊔ V₂) ⊔ V₃ :=
    sup_le
      (le_sup_of_le_left le_sup_left)
      (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  exact le_antisymm h_le h_ge

/--
Certifies that Proposition 3 is satisfied non-vacuously with non-trivial subspaces.
-/
lemma subspace_add_assoc_witness :
    ∃ (V₁ V₂ V₃ : Submodule ℝ ℝ),
      V₁ ≠ ⊥ ∧ (V₁ ⊔ V₂) ⊔ V₃ = V₁ ⊔ (V₂ ⊔ V₃) := by
  refine ⟨⊤, ⊥, ⊤, top_ne_bot, subspace_add_assoc ⊤ ⊥ ⊤⟩

end Proposition3

section Proposition4

/--
Establishes that the zero subspace `⊥` is a right additive identity for
subspace addition.
-/
theorem subspace_add_bot
    (U : Submodule 𝔽 V) :
    U ⊔ ⊥ = U := by
  have h_le : U ⊔ ⊥ ≤ U := sup_le le_rfl bot_le
  have h_ge : U ≤ U ⊔ ⊥ := le_sup_left
  exact le_antisymm h_le h_ge

/--
Establishes that the zero subspace `⊥` is a left additive identity for
subspace addition.
-/
theorem bot_add_subspace
    (U : Submodule 𝔽 V) :
    ⊥ ⊔ U = U := by
  calc
    ⊥ ⊔ U = U ⊔ ⊥ := subspace_add_comm ⊥ U
    _ = U := subspace_add_bot U

/--
Establishes uniqueness of the additive identity for subspace addition: any
subspace `Z` satisfying `U ⊔ Z = U` for all subspaces `U` must equal `⊥`.
-/
theorem subspace_add_identity_unique
    (Z : Submodule 𝔽 V)
    (h_id : ∀ U : Submodule 𝔽 V, U ⊔ Z = U) :
    Z = ⊥ := by
  calc
    Z = ⊥ ⊔ Z := (bot_add_subspace Z).symm
    _ = ⊥ := h_id ⊥

/--
Certifies that the hypothesis of `subspace_add_identity_unique` is jointly
satisfiable and non-vacuous on `ℝ`.
-/
lemma subspace_add_identity_unique_witness :
    ∃ (Z : Submodule ℝ ℝ),
      (∀ U : Submodule ℝ ℝ, U ⊔ Z = U) ∧ Z = ⊥ := by
  exact ⟨⊥, subspace_add_bot, rfl⟩

end Proposition4

section Proposition5

/--
Establishes that the sum of two subspaces equals the zero subspace if and only
if both summands equal the zero subspace.
-/
theorem subspace_add_eq_bot_iff
    (U W : Submodule 𝔽 V) :
    U ⊔ W = ⊥ ↔ U = ⊥ ∧ W = ⊥ := by
  constructor
  · -- Forward direction: `U ⊔ W = ⊥ → U = ⊥ ∧ W = ⊥`.
    intro h_sum
    have h_u_le : U ≤ ⊥ := h_sum ▸ le_sup_left
    have h_w_le : W ≤ ⊥ := h_sum ▸ le_sup_right
    exact ⟨le_antisymm h_u_le bot_le, le_antisymm h_w_le bot_le⟩
  · -- Converse direction: `U = ⊥ ∧ W = ⊥ → U ⊔ W = ⊥`.
    rintro ⟨rfl, rfl⟩
    exact subspace_add_self ⊥

/--
Certifies that Proposition 5 is satisfied non-vacuously on `ℝ`.
-/
lemma subspace_add_eq_bot_iff_witness :
    ∃ (U W : Submodule ℝ ℝ),
      U ⊔ W = ⊥ ∧ U = ⊥ ∧ W = ⊥ := by
  exact ⟨⊥, ⊥, subspace_add_self ⊥, rfl, rfl⟩

end Proposition5

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_self

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_self_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_self_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_comm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_comm_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_comm_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_assoc

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_assoc_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_assoc_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_bot

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.bot_add_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bot_add_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_identity_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_identity_unique

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_identity_unique_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_identity_unique_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_eq_bot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_eq_bot_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_add_eq_bot_iff_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_eq_bot_iff_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3
