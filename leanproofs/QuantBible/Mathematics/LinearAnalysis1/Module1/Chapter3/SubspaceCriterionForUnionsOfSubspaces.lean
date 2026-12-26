import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1 (Module 1 - Formal Vector Spaces)
# Chapter: Chapter 3
# Target: Proposition 1 & Proposition 2: Subspace Criterion for Unions of Subspaces
# Markdown Proof: [[Proof of Subspace Criterion for Unions of Subspaces]]
# Primary Source: Standard Linear Algebra (Axler, *Linear Algebra Done Right*, 4th ed., Chapter 1)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ, ℂ` to an arbitrary `[Field 𝔽]` with the
  explicit characteristic hypothesis `(h_char : (1 : 𝔽) + 1 ≠ 0)` in Proposition 2.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3

-- Shared ambient spaces and canonical typeclasses only (no `Prop` premises bundled here).
variable {𝔽 : Type*} [Field 𝔽] {V : Type*} [AddCommGroup V] [Module 𝔽 V]

section Proposition1

-- Zone 5: Primary Target Theorem (Proposition 1)
/--
Establishes that the union of two subspaces `U₁` and `U₂` of a vector space `V`
over a field `𝔽` forms a subspace of `V` if and only if one subspace is contained
in the other.
-/
theorem union_two_subspaces_iff
    (U₁ U₂ : Submodule 𝔽 V) :
    (∃ U : Submodule 𝔽 V, (U : Set V) = (U₁ : Set V) ∪ (U₂ : Set V)) ↔
      U₁ ≤ U₂ ∨ U₂ ≤ U₁ := by
  constructor
  · -- Forward Direction
    rintro ⟨U, hU⟩
    by_contra h_neither
    push Not at h_neither
    obtain ⟨h_not_12, h_not_21⟩ := h_neither
    -- Step 1: Select vectors in each set difference.
    obtain ⟨u₁, hu₁_in, hu₁_not⟩ : ∃ u₁ ∈ U₁, u₁ ∉ U₂ := Set.not_subset.mp h_not_12
    obtain ⟨u₂, hu₂_in, hu₂_not⟩ : ∃ u₂ ∈ U₂, u₂ ∉ U₁ := Set.not_subset.mp h_not_21
    have hu₁_U : u₁ ∈ U := by
      change u₁ ∈ (U : Set V)
      rw [hU]
      exact Or.inl hu₁_in
    have hu₂_U : u₂ ∈ U := by
      change u₂ ∈ (U : Set V)
      rw [hU]
      exact Or.inr hu₂_in
    have h_sum_U : u₁ + u₂ ∈ (U₁ : Set V) ∪ (U₂ : Set V) := by
      rw [← hU]
      exact U.add_mem hu₁_U hu₂_U
    rcases h_sum_U with h_sum_1 | h_sum_2
    · -- Step 2: If u₁ + u₂ ∈ U₁, then u₂ = (u₁ + u₂) + (-u₁) ∈ U₁.
      have h_neg_u₁ : -u₁ ∈ U₁ := by
        have h_smul : (-1 : 𝔽) • u₁ ∈ U₁ := U₁.smul_mem (-1 : 𝔽) hu₁_in
        simpa [neg_one_smul] using h_smul
      have hu₂_in_1 : u₂ ∈ U₁ := by
        have h_eq : (u₁ + u₂) + (-u₁) = u₂ := by
          rw [add_comm u₁ u₂, add_neg_cancel_right]
        rw [← h_eq]
        exact U₁.add_mem h_sum_1 h_neg_u₁
      exact hu₂_not hu₂_in_1
    · -- Step 3: If u₁ + u₂ ∈ U₂, then u₁ = (u₁ + u₂) + (-u₂) ∈ U₂.
      have h_neg_u₂ : -u₂ ∈ U₂ := by
        have h_smul : (-1 : 𝔽) • u₂ ∈ U₂ := U₂.smul_mem (-1 : 𝔽) hu₂_in
        simpa [neg_one_smul] using h_smul
      have hu₁_in_2 : u₁ ∈ U₂ := by
        have h_eq : (u₁ + u₂) + (-u₂) = u₁ := add_neg_cancel_right u₁ u₂
        rw [← h_eq]
        exact U₂.add_mem h_sum_2 h_neg_u₂
      exact hu₁_not hu₁_in_2
  · -- Converse Direction
    rintro (h12 | h21)
    · refine ⟨U₂, ?_⟩
      exact (Set.union_eq_right.mpr h12).symm
    · refine ⟨U₁, ?_⟩
      exact (Set.union_eq_left.mpr h21).symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma (Proposition 1)
/--
Certifies that the hypotheses of `union_two_subspaces_iff` are jointly satisfiable
by distinct subspaces `U₁ = {0}` and `U₂ = ℝ` over `ℝ`, with non-empty union.
-/
lemma union_two_subspaces_witness :
    ∃ (U₁ U₂ : Submodule ℝ ℝ),
      U₁ ≠ U₂ ∧
      ((U₁ : Set ℝ) ∪ (U₂ : Set ℝ)).Nonempty ∧
      ((∃ U : Submodule ℝ ℝ, (U : Set ℝ) = (U₁ : Set ℝ) ∪ (U₂ : Set ℝ)) ↔
        U₁ ≤ U₂ ∨ U₂ ≤ U₁) := by
  refine ⟨⊥, ⊤, bot_ne_top, ⟨0, Or.inl (Submodule.zero_mem ⊥)⟩, ?_⟩
  exact union_two_subspaces_iff ⊥ ⊤

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Proposition 2)
/--
Establishes that, over a field `𝔽` with `1 + 1 ≠ 0`, the union of three subspaces
`U₁`, `U₂`, and `U₃` of a vector space `V` forms a subspace of `V` if and only if
at least one of the three subspaces contains both of the other two.
-/
theorem union_three_subspaces_iff
    (h_char : (1 : 𝔽) + 1 ≠ 0)
    (U₁ U₂ U₃ : Submodule 𝔽 V) :
    (∃ U : Submodule 𝔽 V, (U : Set V) = (U₁ : Set V) ∪ (U₂ : Set V) ∪ (U₃ : Set V)) ↔
      (U₂ ≤ U₁ ∧ U₃ ≤ U₁) ∨ (U₁ ≤ U₂ ∧ U₃ ≤ U₂) ∨ (U₁ ≤ U₃ ∧ U₂ ≤ U₃) := by
  constructor
  · -- Forward Direction
    rintro ⟨U, hU⟩
    by_contra h_none
    push Not at h_none
    obtain ⟨h_not_1, h_not_2, h_not_3⟩ := h_none
    -- Milestone 1: No subspace is contained in the union of the other two.
    have h_not_1_23 : ¬ ((U₁ : Set V) ⊆ (U₂ : Set V) ∪ (U₃ : Set V)) := by
      intro h_sub
      have h_eq : (U : Set V) = (U₂ : Set V) ∪ (U₃ : Set V) := by
        rw [hU, Set.union_assoc]
        exact Set.union_eq_right.mpr h_sub
      have h_23 : U₂ ≤ U₃ ∨ U₃ ≤ U₂ := (union_two_subspaces_iff U₂ U₃).mp ⟨U, h_eq⟩
      rcases h_23 with h23 | h32
      · have h13 : U₁ ≤ U₃ := by
          intro x hx
          rcases h_sub hx with hx2 | hx3
          · exact h23 hx2
          · exact hx3
        exact absurd h23 (h_not_3 h13)
      · have h12 : U₁ ≤ U₂ := by
          intro x hx
          rcases h_sub hx with hx2 | hx3
          · exact hx2
          · exact h32 hx3
        exact absurd h32 (h_not_2 h12)
    have h_not_2_13 : ¬ ((U₂ : Set V) ⊆ (U₁ : Set V) ∪ (U₃ : Set V)) := by
      intro h_sub
      have h_eq : (U : Set V) = (U₁ : Set V) ∪ (U₃ : Set V) := by
        rw [hU]
        ext x
        simp only [Set.mem_union]
        constructor
        · rintro ((hx1 | hx2) | hx3)
          · exact Or.inl hx1
          · exact h_sub hx2
          · exact Or.inr hx3
        · rintro (hx1 | hx3)
          · exact Or.inl (Or.inl hx1)
          · exact Or.inr hx3
      have h_13 : U₁ ≤ U₃ ∨ U₃ ≤ U₁ := (union_two_subspaces_iff U₁ U₃).mp ⟨U, h_eq⟩
      rcases h_13 with h13 | h31
      · have h23 : U₂ ≤ U₃ := by
          intro x hx
          rcases h_sub hx with hx1 | hx3
          · exact h13 hx1
          · exact hx3
        exact absurd h23 (h_not_3 h13)
      · have h21 : U₂ ≤ U₁ := by
          intro x hx
          rcases h_sub hx with hx1 | hx3
          · exact hx1
          · exact h31 hx3
        exact absurd h31 (h_not_1 h21)
    -- Step 4: Select vectors u₁ ∈ U₁ \ (U₂ ∪ U₃) and u₂ ∈ U₂ \ (U₁ ∪ U₃).
    obtain ⟨u₁, hu₁_1, hu₁_not_23⟩ := Set.not_subset.mp h_not_1_23
    obtain ⟨u₂, hu₂_2, hu₂_not_13⟩ := Set.not_subset.mp h_not_2_13
    have hu₁_not_2 : u₁ ∉ U₂ := fun h => hu₁_not_23 (Or.inl h)
    have hu₁_not_3 : u₁ ∉ U₃ := fun h => hu₁_not_23 (Or.inr h)
    have hu₂_not_1 : u₂ ∉ U₁ := fun h => hu₂_not_13 (Or.inl h)
    have hu₁_U : u₁ ∈ U := by
      change u₁ ∈ (U : Set V)
      rw [hU]
      exact Or.inl (Or.inl hu₁_1)
    have hu₂_U : u₂ ∈ U := by
      change u₂ ∈ (U : Set V)
      rw [hU]
      exact Or.inl (Or.inr hu₂_2)
    have h_neg_u₂_U : -u₂ ∈ U := by
      have h_smul : (-1 : 𝔽) • u₂ ∈ U := U.smul_mem (-1 : 𝔽) hu₂_U
      simpa [neg_one_smul] using h_smul
    -- Milestone 2: Both u₁ + u₂ and u₁ - u₂ lie in U₃.
    have h_add_U : u₁ + u₂ ∈ (U₁ : Set V) ∪ (U₂ : Set V) ∪ (U₃ : Set V) := by
      rw [← hU]
      exact U.add_mem hu₁_U hu₂_U
    have h_add_3 : u₁ + u₂ ∈ U₃ := by
      rcases h_add_U with (h1 | h2) | h3
      · have h_neg_u₁ : -u₁ ∈ U₁ := by
          simpa [neg_one_smul] using U₁.smul_mem (-1 : 𝔽) hu₁_1
        have hu₂_in_1 : u₂ ∈ U₁ := by
          have h_eq : (u₁ + u₂) + (-u₁) = u₂ := by
            rw [add_comm u₁ u₂, add_neg_cancel_right]
          rw [← h_eq]
          exact U₁.add_mem h1 h_neg_u₁
        exact absurd hu₂_in_1 hu₂_not_1
      · have h_neg_u₂ : -u₂ ∈ U₂ := by
          simpa [neg_one_smul] using U₂.smul_mem (-1 : 𝔽) hu₂_2
        have hu₁_in_2 : u₁ ∈ U₂ := by
          have h_eq : (u₁ + u₂) + (-u₂) = u₁ := add_neg_cancel_right u₁ u₂
          rw [← h_eq]
          exact U₂.add_mem h2 h_neg_u₂
        exact absurd hu₁_in_2 hu₁_not_2
      · exact h3
    have h_sub_U : u₁ - u₂ ∈ (U₁ : Set V) ∪ (U₂ : Set V) ∪ (U₃ : Set V) := by
      rw [← hU, sub_eq_add_neg]
      exact U.add_mem hu₁_U h_neg_u₂_U
    have h_sub_3 : u₁ - u₂ ∈ U₃ := by
      rcases h_sub_U with (h1 | h2) | h3
      · have h_neg_diff : -(u₁ - u₂) ∈ U₁ := by
          simpa [neg_one_smul] using U₁.smul_mem (-1 : 𝔽) h1
        have hu₂_in_1 : u₂ ∈ U₁ := by
          have h_eq : u₁ + (-(u₁ - u₂)) = u₂ := by
            rw [sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
          rw [← h_eq]
          exact U₁.add_mem hu₁_1 h_neg_diff
        exact absurd hu₂_in_1 hu₂_not_1
      · have hu₁_in_2 : u₁ ∈ U₂ := by
          have h_eq : (u₁ - u₂) + u₂ = u₁ := sub_add_cancel u₁ u₂
          rw [← h_eq]
          exact U₂.add_mem h2 hu₂_2
        exact absurd hu₁_in_2 hu₁_not_2
      · exact h3
    -- Step 5: Compute (1 + 1) • u₁ = (u₁ + u₂) + (u₁ - u₂) ∈ U₃.
    have h_two_u₁_3 : ((1 : 𝔽) + 1) • u₁ ∈ U₃ := by
      have h_eq : ((1 : 𝔽) + 1) • u₁ = (u₁ + u₂) + (u₁ - u₂) := by
        calc
          ((1 : 𝔽) + 1) • u₁
            = ((1 : 𝔽) • u₁ + (1 : 𝔽) • u₁) + 0 := by
                rw [add_smul, add_zero]
          _ = (u₁ + u₁) + (u₂ + (-u₂)) := by
                rw [one_smul, add_neg_cancel]
          _ = (u₁ + u₂) + (u₁ - u₂) := by
                rw [sub_eq_add_neg]
                abel
      rw [h_eq]
      exact U₃.add_mem h_add_3 h_sub_3
    -- Step 6: Invert 2 = 1 + 1 using the characteristic assumption.
    have hu₁_in_3 : u₁ ∈ U₃ := by
      have h_eq : (((1 : 𝔽) + 1)⁻¹) • (((1 : 𝔽) + 1) • u₁) = u₁ := by
        rw [smul_smul, inv_mul_cancel₀ h_char, one_smul]
      rw [← h_eq]
      exact U₃.smul_mem (((1 : 𝔽) + 1)⁻¹) h_two_u₁_3
    exact hu₁_not_3 hu₁_in_3
  · -- Converse Direction
    rintro (⟨h21, h31⟩ | ⟨h12, h32⟩ | ⟨h13, h23⟩)
    · refine ⟨U₁, ?_⟩
      ext x
      simp only [Set.mem_union]
      constructor
      · intro hx
        exact Or.inl (Or.inl hx)
      · rintro ((hx1 | hx2) | hx3)
        · exact hx1
        · exact h21 hx2
        · exact h31 hx3
    · refine ⟨U₂, ?_⟩
      ext x
      simp only [Set.mem_union]
      constructor
      · intro hx
        exact Or.inl (Or.inr hx)
      · rintro ((hx1 | hx2) | hx3)
        · exact h12 hx1
        · exact hx2
        · exact h32 hx3
    · refine ⟨U₃, ?_⟩
      ext x
      simp only [Set.mem_union]
      constructor
      · intro hx
        exact Or.inr hx
      · rintro ((hx1 | hx2) | hx3)
        · exact h13 hx1
        · exact h23 hx2
        · exact hx3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma (Proposition 2)
/--
Certifies that the hypotheses of `union_three_subspaces_iff` are jointly satisfiable
over `ℝ` with `U₁ = {0}` and `U₂ = U₃ = ℝ`, including `1 + 1 ≠ 0` and non-degeneracy.
-/
lemma union_three_subspaces_witness :
    ∃ (U₁ U₂ U₃ : Submodule ℝ ℝ),
      (1 : ℝ) + 1 ≠ 0 ∧
      U₁ ≠ U₂ ∧
      ((U₁ : Set ℝ) ∪ (U₂ : Set ℝ) ∪ (U₃ : Set ℝ)).Nonempty ∧
      ((∃ U : Submodule ℝ ℝ, (U : Set ℝ) = (U₁ : Set ℝ) ∪ (U₂ : Set ℝ) ∪ (U₃ : Set ℝ)) ↔
        (U₂ ≤ U₁ ∧ U₃ ≤ U₁) ∨ (U₁ ≤ U₂ ∧ U₃ ≤ U₂) ∨ (U₁ ≤ U₃ ∧ U₂ ≤ U₃)) := by
  have h_char : (1 : ℝ) + 1 ≠ 0 := by norm_num
  refine ⟨⊥, ⊤, ⊤, h_char, bot_ne_top, ⟨0, Or.inl (Or.inl (Submodule.zero_mem ⊥))⟩, ?_⟩
  exact union_three_subspaces_iff h_char ⊥ ⊤ ⊤

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.union_two_subspaces_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_two_subspaces_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.union_two_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_two_subspaces_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.union_three_subspaces_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_three_subspaces_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.union_three_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_three_subspaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3
