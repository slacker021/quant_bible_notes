-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 1 - Basic Properties of Real Numbers
# Target: Proposition: Consequences of the Order Axioms
# Markdown Proof: [[Proof of Consequences of Order Axioms]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1

-- Zone 5 & Zone 6: Multi-Proposition Layout

section Proposition1

/--
Establishes the Law of Trichotomy for `ℝ`: for any `x, y : ℝ`, precisely one of
`x < y`, `x = y`, or `y < x` holds.
-/
theorem order_trichotomy
    (x y : ℝ) :
    (x < y ∧ x ≠ y ∧ ¬ (y < x)) ∨
    (¬ (x < y) ∧ x = y ∧ ¬ (y < x)) ∨
    (¬ (x < y) ∧ x ≠ y ∧ y < x) := by
  by_cases h_eq : x = y
  · -- Case 1: `x = y` excludes both strict inequalities.
    right
    left
    refine ⟨?_, h_eq, ?_⟩
    · intro h_lt
      exact (lt_iff_le_and_ne.mp h_lt).2 h_eq
    · intro h_gt
      exact (lt_iff_le_and_ne.mp h_gt).2 h_eq.symm
  · -- Case 2: `x ≠ y`; apply totality of `≤`.
    rcases le_total x y with h_le | h_ge
    · left
      have h_lt : x < y := lt_iff_le_and_ne.mpr ⟨h_le, h_eq⟩
      refine ⟨h_lt, h_eq, ?_⟩
      intro h_gt
      have h_yx : y ≤ x := (lt_iff_le_and_ne.mp h_gt).1
      exact h_eq (le_antisymm h_le h_yx)
    · right
      right
      have h_gt : y < x := lt_iff_le_and_ne.mpr ⟨h_ge, Ne.symm h_eq⟩
      refine ⟨?_, h_eq, h_gt⟩
      intro h_lt
      have h_xy : x ≤ y := (lt_iff_le_and_ne.mp h_lt).1
      exact h_eq (le_antisymm h_xy h_ge)

-- Exemption: `order_trichotomy` quantifies exclusively over `ℝ` without custom `Prop` premises.

end Proposition1

section Proposition2

/--
Establishes strict transitivity (Assertion 1): if `x < y` and `y ≤ z`, then `x < z`.
-/
theorem strict_transitivity_lt_le
    (x y z : ℝ)
    (h_lt : x < y)
    (h_le : y ≤ z) :
    x < z := by
  -- Milestone 1: Decompose `x < y` and derive `x ≤ z` by transitivity of `≤`.
  obtain ⟨h_xy, h_ne_xy⟩ := lt_iff_le_and_ne.mp h_lt
  have h_xz : x ≤ z := le_trans h_xy h_le
  -- Milestone 2: Rule out `x = z` by antisymmetry.
  have h_ne_xz : x ≠ z := by
    intro h_eq
    have h_yx : y ≤ x := h_eq ▸ h_le
    exact h_ne_xy (le_antisymm h_xy h_yx)
  exact lt_iff_le_and_ne.mpr ⟨h_xz, h_ne_xz⟩

/--
Certifies that the premises of `strict_transitivity_lt_le` are jointly satisfiable
by distinct real numbers.
-/
lemma strict_transitivity_lt_le_witness :
    ∃ x y z : ℝ, x < y ∧ y ≤ z ∧ y ≠ z := by
  exact ⟨0, 1, 2, by norm_num, by norm_num, by norm_num⟩

/--
Establishes strict transitivity (Assertion 2): if `x ≤ y` and `y < z`, then `x < z`.
-/
theorem strict_transitivity_le_lt
    (x y z : ℝ)
    (h_le : x ≤ y)
    (h_lt : y < z) :
    x < z := by
  -- Milestone 1: Decompose `y < z` and derive `x ≤ z` by transitivity of `≤`.
  obtain ⟨h_yz, h_ne_yz⟩ := lt_iff_le_and_ne.mp h_lt
  have h_xz : x ≤ z := le_trans h_le h_yz
  -- Milestone 2: Rule out `x = z` by antisymmetry.
  have h_ne_xz : x ≠ z := by
    intro h_eq
    have h_zy : z ≤ y := h_eq ▸ h_le
    exact h_ne_yz (le_antisymm h_yz h_zy)
  exact lt_iff_le_and_ne.mpr ⟨h_xz, h_ne_xz⟩

/--
Certifies that the premises of `strict_transitivity_le_lt` are jointly satisfiable
by distinct real numbers.
-/
lemma strict_transitivity_le_lt_witness :
    ∃ x y z : ℝ, x ≤ y ∧ y < z ∧ x ≠ y := by
  exact ⟨0, 1, 2, by norm_num, by norm_num, by norm_num⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.order_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_trichotomy

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.strict_transitivity_lt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strict_transitivity_lt_le

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.strict_transitivity_lt_le_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strict_transitivity_lt_le_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.strict_transitivity_le_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strict_transitivity_le_lt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.strict_transitivity_le_lt_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strict_transitivity_le_lt_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1
