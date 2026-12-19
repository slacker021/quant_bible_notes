-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Insert

/-!
# Volume: Mathematics - Real Analysis 1
# Chapter: Module 1 - Chapter 3 - Cartesian Products and Relations
# Target: Theorem: Fundamental Contract of Ordered Coordinates
# Markdown Proof: [[Proof of the Fundamental Contract of Ordered Coordinates]]
# Primary Source: Kazimierz Kuratowski, *Sur la notion de l'ordre dans la Théorie des Ensembles*,
  Fundamenta Mathematicae 2 (1921), 161–171 (DOI: 10.4064/fm-2-1-161-171)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the Kuratowski ordered pair `(x, y) := {{x}, {x, y}}` as a set of subsets of `α`.

**Reference:** Kazimierz Kuratowski, *Sur la notion de l'ordre dans la Théorie des Ensembles*,
Fundamenta Mathematicae 2 (1921), 161–171, DOI: `10.4064/fm-2-1-161-171`.
-/
def KuratowskiPair {α : Type*} (x y : α) : Set (Set α) :=
  {{x}, {x, y}}

/--
Verifies that `KuratowskiPair` collapses to the nested singleton `{{x}}` along the diagonal
`x = y`.
-/
lemma kuratowski_pair_diag {α : Type*} (x : α) :
    KuratowskiPair x x = {{x}} := by
  have h_inner : ({x, x} : Set α) = {x} := Set.pair_eq_singleton x
  calc
    KuratowskiPair x x = {{x}, {x, x}} := rfl
    _ = {{x}, {x}} := by rw [h_inner]
    _ = {{x}} := Set.pair_eq_singleton ({x} : Set α)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Extracts equality of elements from equality of singleton sets.
-/
private lemma eq_of_singleton_eq_singleton {α : Type*} {a b : α}
    (h : ({a} : Set α) = {b}) :
    a = b := by
  have h_mem : a ∈ ({b} : Set α) := by
    rw [← h]
    exact Set.mem_singleton a
  exact Set.mem_singleton_iff.mp h_mem

/--
Extracts coordinate equalities when a doubleton set collapses to a singleton set.
-/
private lemma eq_of_pair_eq_singleton {α : Type*} {a b c : α}
    (h : ({a, b} : Set α) = {c}) :
    a = c ∧ b = c := by
  have ha : a = c := by
    have h_mem : a ∈ ({c} : Set α) := by
      rw [← h]
      exact Set.mem_insert a {b}
    exact Set.mem_singleton_iff.mp h_mem
  have hb : b = c := by
    have h_mem : b ∈ ({c} : Set α) := by
      rw [← h]
      exact Set.mem_insert_of_mem a (Set.mem_singleton b)
    exact Set.mem_singleton_iff.mp h_mem
  exact ⟨ha, hb⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Fundamental Contract of Ordered Coordinates for the Kuratowski ordered pair:
`KuratowskiPair x y = KuratowskiPair u v` holds if and only if `x = u` and `y = v`.
-/
theorem fundamental_contract_of_ordered_coordinates
    {α : Type*}
    (x y u v : α) :
    KuratowskiPair x y = KuratowskiPair u v ↔ x = u ∧ y = v := by
  constructor
  · -- Necessity: assume `{{x}, {x, y}} = {{u}, {u, v}}`.
    intro h_pair
    classical
    by_cases h_xy : x = y
    · -- Case 1: `x = y`, so the left-hand side collapses to `{{x}}`.
      have h_lhs : KuratowskiPair x y = {{x}} := by
        rw [h_xy]
        exact kuratowski_pair_diag y
      have h_rhs_singleton : ({{u}, {u, v}} : Set (Set α)) = {{x}} := by
        calc
          ({{u}, {u, v}} : Set (Set α)) = KuratowskiPair u v := rfl
          _ = KuratowskiPair x y := h_pair.symm
          _ = {{x}} := h_lhs
      have h_elems : ({u} : Set α) = {x} ∧ ({u, v} : Set α) = {x} :=
        eq_of_pair_eq_singleton h_rhs_singleton
      have h_ux : u = x := eq_of_singleton_eq_singleton h_elems.1
      have h_uvx : u = x ∧ v = x := eq_of_pair_eq_singleton h_elems.2
      exact ⟨h_ux.symm, h_xy.symm.trans h_uvx.2.symm⟩
    · -- Case 2: `x ≠ y`, so `{x}` and `{x, y}` are distinct.
      have h_distinct_xy : ({x} : Set α) ≠ {x, y} := by
        intro h_eq
        have h_xy_eq : x = x ∧ y = x := eq_of_pair_eq_singleton h_eq.symm
        exact h_xy h_xy_eq.2.symm
      have h_distinct_uv : u ≠ v := by
        intro h_uv
        have h_rhs : KuratowskiPair u v = {{u}} := by
          rw [h_uv]
          exact kuratowski_pair_diag v
        have h_lhs_singleton : ({{x}, {x, y}} : Set (Set α)) = {{u}} := by
          calc
            ({{x}, {x, y}} : Set (Set α)) = KuratowskiPair x y := rfl
            _ = KuratowskiPair u v := h_pair
            _ = {{u}} := h_rhs
        have h_elems : ({x} : Set α) = {u} ∧ ({x, y} : Set α) = {u} :=
          eq_of_pair_eq_singleton h_lhs_singleton
        exact h_distinct_xy (h_elems.1.trans h_elems.2.symm)
      -- Milestone 1: Identify `{x} = {u}` and deduce `x = u`.
      have h_x_mem_rhs : ({x} : Set α) ∈ ({{u}, {u, v}} : Set (Set α)) := by
        change ({x} : Set α) ∈ KuratowskiPair u v
        rw [← h_pair]
        exact Set.mem_insert ({x} : Set α) {{x, y}}
      have h_sing_eq : ({x} : Set α) = {u} := by
        rcases Set.mem_insert_iff.mp h_x_mem_rhs with h_eq | h_mem
        · exact h_eq
        · have h_eq_pair : ({x} : Set α) = {u, v} := Set.mem_singleton_iff.mp h_mem
          have h_uvx : u = x ∧ v = x := eq_of_pair_eq_singleton h_eq_pair.symm
          exact False.elim (h_distinct_uv (h_uvx.1.trans h_uvx.2.symm))
      have h_xu : x = u := eq_of_singleton_eq_singleton h_sing_eq
      -- Milestone 2: Identify `{x, y} = {u, v}` and deduce `y = v`.
      have h_xy_mem_rhs : ({x, y} : Set α) ∈ ({{u}, {u, v}} : Set (Set α)) := by
        change ({x, y} : Set α) ∈ KuratowskiPair u v
        rw [← h_pair]
        exact Set.mem_insert_of_mem ({x} : Set α) (Set.mem_singleton ({x, y} : Set α))
      have h_double_eq : ({x, y} : Set α) = {u, v} := by
        rcases Set.mem_insert_iff.mp h_xy_mem_rhs with h_eq | h_mem
        · exact False.elim (h_distinct_xy (h_sing_eq.trans h_eq.symm))
        · exact Set.mem_singleton_iff.mp h_mem
      have h_double_sub : ({x, y} : Set α) = {x, v} := by
        rw [← h_xu] at h_double_eq
        exact h_double_eq
      have h_y_mem : y ∈ ({x, v} : Set α) := by
        rw [← h_double_sub]
        exact Set.mem_insert_of_mem x (Set.mem_singleton y)
      have h_yv : y = v := by
        rcases Set.mem_insert_iff.mp h_y_mem with h_yx | h_mem
        · exact False.elim (h_xy h_yx.symm)
        · exact Set.mem_singleton_iff.mp h_mem
      exact ⟨h_xu, h_yv⟩
  · -- Sufficiency: substitute `x = u` and `y = v` directly.
    rintro ⟨h_xu, h_yv⟩
    rw [h_xu, h_yv]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `fundamental_contract_of_ordered_coordinates` applies to a non-trivial domain
with distinct coordinates whose ordered pairs are asymmetric.
-/
lemma fundamental_contract_of_ordered_coordinates_witness :
    ∃ (x y : ℕ),
      x ≠ y ∧
      KuratowskiPair x y ≠ KuratowskiPair y x ∧
      (KuratowskiPair x y = KuratowskiPair x y ↔ x = x ∧ y = y) := by
  refine ⟨0, 1, by decide, ?_, fundamental_contract_of_ordered_coordinates 0 1 0 1⟩
  intro h_eq
  have h_coords : (0 : ℕ) = 1 ∧ (1 : ℕ) = 0 :=
    (fundamental_contract_of_ordered_coordinates 0 1 1 0).mp h_eq
  exact Nat.zero_ne_one h_coords.1

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.kuratowski_pair_diag' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms kuratowski_pair_diag

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.fundamental_contract_of_ordered_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fundamental_contract_of_ordered_coordinates

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.fundamental_contract_of_ordered_coordinates_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fundamental_contract_of_ordered_coordinates_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3
