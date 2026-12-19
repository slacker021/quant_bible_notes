-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Theorem: Principle of Mathematical Induction
# Markdown Proof: [[Proof that Induction Works]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Predicate characterizing an inductive subset of the real numbers containing unity.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.2.1, Definition 1, ISBN: `978-3-662-48790-7`.
-/
def IsInductiveSet (X : Set ℝ) : Prop :=
  (1 : ℝ) ∈ X ∧ ∀ x ∈ X, x + 1 ∈ X

/--
The set of natural numbers embedded in `ℝ`, defined as the intersection of all
inductive subsets of `ℝ` containing `1`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.2.1, Definition 2, ISBN: `978-3-662-48790-7`.
-/
def RealNat : Set ℝ :=
  ⋂₀ { X : Set ℝ | IsInductiveSet X }

/--
Verifies that `1` belongs to `RealNat`.
-/
lemma one_mem_realNat : (1 : ℝ) ∈ RealNat := by
  intro X hX
  exact hX.1

/--
Verifies that `RealNat` is closed under succession `x ↦ x + 1`.
-/
lemma add_one_mem_realNat {x : ℝ} (hx : x ∈ RealNat) : x + 1 ∈ RealNat := by
  intro X hX
  exact hX.2 x (hx X hX)

/--
Verifies that `RealNat` coincides with the image of positive canonical natural numbers
under the canonical coercion `ℕ → ℝ`.
-/
lemma realNat_eq_pos_natCast :
    RealNat = { x : ℝ | ∃ n : ℕ, 0 < n ∧ (n : ℝ) = x } := by
  ext x
  constructor
  · intro hx
    -- Show that the image of positive `ℕ` is itself an inductive subset of `ℝ`.
    have h_ind : IsInductiveSet { y : ℝ | ∃ n : ℕ, 0 < n ∧ (n : ℝ) = y } := by
      constructor
      · exact ⟨1, by norm_num, by norm_num⟩
      · rintro y ⟨n, hn_pos, rfl⟩
        refine ⟨n + 1, Nat.succ_pos n, ?_⟩
        push_cast
        rfl
    exact hx _ h_ind
  · rintro ⟨n, hn_pos, rfl⟩
    cases n with
    | zero => exact False.elim (lt_irrefl 0 hn_pos)
    | succ k =>
      induction k with
      | zero =>
        simpa using one_mem_realNat
      | succ m ih =>
        have h_eq : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          rfl
        rw [h_eq]
        exact add_one_mem_realNat (ih (Nat.succ_pos m))

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes the Principle of Mathematical Induction: any subset `E ⊆ RealNat`
containing `1` and closed under succession on `RealNat` equals `RealNat`.
-/
theorem induction_principle
    (E : Set ℝ)
    (h_sub : E ⊆ RealNat)
    (h_base : (1 : ℝ) ∈ E)
    (h_step : ∀ n ∈ RealNat, n ∈ E → n + 1 ∈ E) :
    E = RealNat := by
  -- Milestone 1: Verify that `E` is an inductive subset of `ℝ`.
  have h_E_ind : IsInductiveSet E := by
    constructor
    · exact h_base
    · intro x hx
      exact h_step x (h_sub hx) hx
  -- Milestone 2: Because `E` belongs to the inductive family, `RealNat ⊆ E`.
  have h_sup : RealNat ⊆ E := by
    intro x hx
    exact hx E h_E_ind
  -- Milestone 3: Combine both inclusions by set extensionality.
  exact Set.Subset.antisymm h_sub h_sup

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `induction_principle` are jointly satisfiable
by a non-trivial subset of `RealNat`.
-/
lemma induction_principle_witness :
    ∃ E : Set ℝ,
      E ⊆ RealNat ∧
      (1 : ℝ) ∈ E ∧
      (∀ n ∈ RealNat, n ∈ E → n + 1 ∈ E) ∧
      E.Nontrivial := by
  refine ⟨RealNat, Set.Subset.rfl, one_mem_realNat, ?_, ?_⟩
  · intro n _ hn
    exact add_one_mem_realNat hn
  · refine ⟨1, one_mem_realNat, 2, ?_, by norm_num⟩
    have h_two : (1 : ℝ) + 1 = 2 := by norm_num
    rw [← h_two]
    exact add_one_mem_realNat one_mem_realNat

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.one_mem_realNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_mem_realNat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.add_one_mem_realNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_one_mem_realNat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_eq_pos_natCast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_eq_pos_natCast

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.induction_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms induction_principle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.induction_principle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms induction_principle_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
