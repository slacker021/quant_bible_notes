-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Lemmas 1 and 2: Von Neumann Ordinal Embeddings (Successor and Well-Ordering)
# Markdown Proof: [[Proof of Von-Neumann Ordinal Embeddings]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Von Neumann sets and ordinals are represented canonically by `ZFSet` and `ZFSet.IsOrdinal`,
  with successor `x⁺ := insert x x` (`x ∪ {x}`). Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

universe u

section Lemma1

/--
Establishes Lemma 1 (Injectivity of Successor Mappings): for any ZFC sets `x` and `y`,
if `x ∪ {x} = y ∪ {y}` (written `insert x x = insert y y`), then `x = y`.
-/
theorem von_neumann_succ_injective
    (x y : ZFSet.{u})
    (h_eq : insert x x = insert y y) :
    x = y := by
  -- Milestone 1: Assume `x ≠ y` for contradiction and deduce the mutual membership cycle.
  by_contra h_ne
  have hx_mem : x ∈ insert y y := by
    rw [← h_eq]
    exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have hx_in_y : x ∈ y := by
    rcases ZFSet.mem_insert_iff.mp hx_mem with h_xy | h_in
    · exact False.elim (h_ne h_xy)
    · exact h_in
  have hy_mem : y ∈ insert x x := by
    rw [h_eq]
    exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have hy_in_x : y ∈ x := by
    rcases ZFSet.mem_insert_iff.mp hy_mem with h_yx | h_in
    · exact False.elim (h_ne h_yx.symm)
    · exact h_in
  -- Milestone 2: Apply the Axiom of Regularity to the pair `S = {x, y}` to obtain a contradiction.
  let S : ZFSet.{u} := {x, y}
  have hS_ne : S ≠ ∅ := by
    intro h0
    have hxS : x ∈ S := ZFSet.mem_pair.mpr (Or.inl rfl)
    rw [h0] at hxS
    exact ZFSet.notMem_empty x hxS
  obtain ⟨z, hzS, hz_disj⟩ := ZFSet.regularity S hS_ne
  rcases ZFSet.mem_pair.mp hzS with hz_eq | hz_eq
  · rw [hz_eq] at hz_disj
    have hy_inter : y ∈ S ∩ x := ZFSet.mem_inter.mpr ⟨ZFSet.mem_pair.mpr (Or.inr rfl), hy_in_x⟩
    rw [hz_disj] at hy_inter
    exact ZFSet.notMem_empty y hy_inter
  · rw [hz_eq] at hz_disj
    have hx_inter : x ∈ S ∩ y := ZFSet.mem_inter.mpr ⟨ZFSet.mem_pair.mpr (Or.inl rfl), hx_in_y⟩
    rw [hz_disj] at hx_inter
    exact ZFSet.notMem_empty x hx_inter

/--
Certifies that the premises of `von_neumann_succ_injective` are jointly satisfiable
by the non-empty ordinal `1 = insert ∅ ∅`.
-/
lemma von_neumann_succ_injective_witness :
    ∃ x y : ZFSet.{u},
      insert x x = insert y y ∧
      x ≠ ∅ := by
  refine ⟨insert ∅ ∅, insert ∅ ∅, rfl, ?_⟩
  intro h0
  have h_mem : (∅ : ZFSet.{u}) ∈ insert ∅ ∅ := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  rw [h0] at h_mem
  exact ZFSet.notMem_empty ∅ h_mem

end Lemma1

section Lemma2

/--
Establishes the Immediate Successor Property: for every ZFC set `x`, `x ∈ insert x x`,
and no set `z` lies strictly between `x` and `insert x x` under set membership.
-/
theorem von_neumann_immediate_successor
    (x : ZFSet.{u}) :
    x ∈ insert x x ∧ ∀ z : ZFSet.{u}, z ∈ insert x x → ¬ (x ∈ z) := by
  refine ⟨ZFSet.mem_insert_iff.mpr (Or.inl rfl), ?_⟩
  intro z hz hxz
  rcases ZFSet.mem_insert_iff.mp hz with hz_eq | hzx
  · rw [hz_eq] at hxz
    exact ZFSet.mem_irrefl x hxz
  · exact ZFSet.mem_asymm hxz hzx

/--
Establishes the Well-Ordering Principle for von Neumann ordinals: every non-empty
ZFC set `X` consisting of von Neumann ordinals contains a minimal element `x_min ∈ X`
satisfying `x_min ∈ x ∨ x_min = x` for all `x ∈ X`.
-/
theorem von_neumann_well_ordering
    (X : ZFSet.{u})
    (hX_ne : X ≠ ∅)
    (hX_ord : ∀ x ∈ X, x.IsOrdinal) :
    ∃ x_min ∈ X, ∀ x ∈ X, x_min ∈ x ∨ x_min = x := by
  -- Milestone 1: Apply the Axiom of Regularity to `X` to obtain `x_min ∈ X` with `X ∩ x_min = ∅`.
  obtain ⟨x_min, hx_min_mem, hx_min_disj⟩ := ZFSet.regularity X hX_ne
  refine ⟨x_min, hx_min_mem, ?_⟩
  -- Milestone 2: Combine disjointness with ordinal trichotomy to rule out `x ∈ x_min`.
  intro x hx
  have h_not_lt : x ∉ x_min := by
    intro hx_in_min
    have hx_inter : x ∈ X ∩ x_min := ZFSet.mem_inter.mpr ⟨hx, hx_in_min⟩
    rw [hx_min_disj] at hx_inter
    exact ZFSet.notMem_empty x hx_inter
  rcases ZFSet.IsOrdinal.mem_trichotomous (hX_ord x_min hx_min_mem) (hX_ord x hx) with
    h_lt | h_eq | h_gt
  · exact Or.inl h_lt
  · exact Or.inr h_eq
  · exact False.elim (h_not_lt h_gt)

/--
Certifies that the premises of `von_neumann_well_ordering` are jointly satisfiable
by the two-element set `{0, 1}` of von Neumann ordinals.
-/
lemma von_neumann_well_ordering_witness :
    ∃ X : ZFSet.{u},
      X ≠ ∅ ∧
      (∀ x ∈ X, x.IsOrdinal) ∧
      ∃ a ∈ X, ∃ b ∈ X, a ≠ b := by
  let one : ZFSet.{u} := insert ∅ ∅
  have h_one_ne : one ≠ ∅ := by
    intro h0
    have h_mem : (∅ : ZFSet.{u}) ∈ one := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
    rw [h0] at h_mem
    exact ZFSet.notMem_empty ∅ h_mem
  have h_one_ord : one.IsOrdinal := by
    rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    refine ⟨?_, ?_⟩
    · intro y hy z hz
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hy0
      · exact False.elim (ZFSet.notMem_empty z hz)
      · exact False.elim (ZFSet.notMem_empty y hy0)
    · intro y hy
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hy0
      · exact ZFSet.isTransitive_empty
      · exact False.elim (ZFSet.notMem_empty y hy0)
  let X : ZFSet.{u} := {∅, one}
  refine ⟨X, ?_, ?_, ∅, ZFSet.mem_pair.mpr (Or.inl rfl), one,
    ZFSet.mem_pair.mpr (Or.inr rfl), h_one_ne.symm⟩
  · intro h0
    have h_mem : (∅ : ZFSet.{u}) ∈ X := ZFSet.mem_pair.mpr (Or.inl rfl)
    rw [h0] at h_mem
    exact ZFSet.notMem_empty ∅ h_mem
  · intro x hx
    rcases ZFSet.mem_pair.mp hx with rfl | rfl
    · exact ZFSet.isOrdinal_empty
    · exact h_one_ord

end Lemma2

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.von_neumann_succ_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms von_neumann_succ_injective

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.von_neumann_succ_injective_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms von_neumann_succ_injective_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.von_neumann_immediate_successor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms von_neumann_immediate_successor

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.von_neumann_well_ordering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms von_neumann_well_ordering

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.von_neumann_well_ordering_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms von_neumann_well_ordering_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
