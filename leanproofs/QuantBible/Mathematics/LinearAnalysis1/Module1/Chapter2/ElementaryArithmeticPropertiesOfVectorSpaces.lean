-- Zone 1: Targeted Imports
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 1 - Formal Vector Spaces)
# Chapter: Chapter 2
# Target: Propositions 1-5: Elementary Arithmetic Properties of Vector Spaces
# Markdown Proof: [[Proof of Elementary Arithmetic Properties of Vector Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 1, 1.30-1.33
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown note restricts scalars to `ℝ` or `ℂ`; this formalization generalizes
  to an arbitrary field `F` with canonical Mathlib typeclasses `[Field F]`,
  `[AddCommGroup V]`, and `[Module F V]`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

section Proposition1

/--
Establishes that multiplying any vector by the scalar additive identity
yields the vector additive identity.
-/
theorem proposition_1 (v : V) : (0 : F) • v = (0 : V) := by
  -- Milestone 1: Expand `0 • v` using `0 + 0 = 0` and scalar distributivity.
  have h_idemp : (0 : F) • v = (0 : F) • v + (0 : F) • v := by
    calc
      (0 : F) • v = ((0 : F) + (0 : F)) • v := by rw [add_zero]
      _ = (0 : F) • v + (0 : F) • v := add_smul (0 : F) (0 : F) v
  -- Milestone 2: Add the additive inverse `-((0 : F) • v)` on the right and simplify.
  have h_zero : (0 : V) = (0 : F) • v := by
    calc
      (0 : V) = (0 : F) • v + -((0 : F) • v) := (add_neg_cancel ((0 : F) • v)).symm
      _ = ((0 : F) • v + (0 : F) • v) + -((0 : F) • v) := by rw [← h_idemp]
      _ = (0 : F) • v + ((0 : F) • v + -((0 : F) • v)) := add_assoc _ _ _
      _ = (0 : F) • v + (0 : V) := by rw [add_neg_cancel]
      _ = (0 : F) • v := add_zero _
  exact h_zero.symm

end Proposition1

section Proposition2

/--
Establishes that multiplying the vector additive identity by any scalar
yields the vector additive identity.
-/
theorem proposition_2 (a : F) : a • (0 : V) = (0 : V) := by
  -- Milestone 1: Expand `a • 0` using `0 + 0 = 0` and vector distributivity.
  have h_idemp : a • (0 : V) = a • (0 : V) + a • (0 : V) := by
    calc
      a • (0 : V) = a • ((0 : V) + (0 : V)) := by rw [add_zero]
      _ = a • (0 : V) + a • (0 : V) := smul_add a (0 : V) (0 : V)
  -- Milestone 2: Add the additive inverse `-(a • 0)` on the right and simplify.
  have h_zero : (0 : V) = a • (0 : V) := by
    calc
      (0 : V) = a • (0 : V) + -(a • (0 : V)) := (add_neg_cancel (a • (0 : V))).symm
      _ = (a • (0 : V) + a • (0 : V)) + -(a • (0 : V)) := by rw [← h_idemp]
      _ = a • (0 : V) + (a • (0 : V) + -(a • (0 : V))) := add_assoc _ _ _
      _ = a • (0 : V) + (0 : V) := by rw [add_neg_cancel]
      _ = a • (0 : V) := add_zero _
  exact h_zero.symm

end Proposition2

section Proposition3

/--
Establishes that multiplying any vector by `-1` yields its additive inverse.
-/
theorem proposition_3 (v : V) : (-1 : F) • v = -v := by
  -- Milestone 1: Show that `(-1) • v` satisfies the additive inverse equation for `v`.
  have h_sum : v + (-1 : F) • v = (0 : V) := by
    calc
      v + (-1 : F) • v = (1 : F) • v + (-1 : F) • v := by rw [one_smul]
      _ = ((1 : F) + (-1 : F)) • v := (add_smul (1 : F) (-1 : F) v).symm
      _ = (0 : F) • v := by rw [add_neg_cancel]
      _ = (0 : V) := proposition_1 v
  -- Milestone 2: Conclude by uniqueness of the additive inverse.
  exact eq_neg_of_add_eq_zero_right h_sum

end Proposition3

section Proposition4

/--
Establishes that the additive inverse operator on vectors is an involution.
-/
theorem proposition_4 (v : V) : -(-v) = v := by
  -- Milestone 1: Show that `v` satisfies the additive inverse equation for `-v`.
  have h_sum : (-v) + v = (0 : V) := by
    calc
      (-v) + v = v + (-v) := add_comm (-v) v
      _ = (0 : V) := add_neg_cancel v
  -- Milestone 2: Conclude by uniqueness of the additive inverse.
  exact (eq_neg_of_add_eq_zero_right h_sum).symm

end Proposition4

section Proposition5

/--
Establishes that a vanishing scalar multiple implies either a zero scalar
or a zero vector.
-/
theorem proposition_5 (a : F) (v : V) (h_av : a • v = (0 : V)) :
    a = (0 : F) ∨ v = (0 : V) := by
  classical
  by_cases h_a : a = (0 : F)
  · exact Or.inl h_a
  · right
    -- Milestone 1: Guard the field inverse with `a ≠ 0` and apply `a⁻¹ * a = 1`.
    have h_inv : a⁻¹ * a = (1 : F) := inv_mul_cancel₀ h_a
    -- Milestone 2: Isolate `v` using scalar associativity, `h_av`, and `proposition_2`.
    calc
      v = (1 : F) • v := (one_smul F v).symm
      _ = (a⁻¹ * a) • v := by rw [h_inv]
      _ = a⁻¹ • (a • v) := mul_smul a⁻¹ a v
      _ = a⁻¹ • (0 : V) := by rw [h_av]
      _ = (0 : V) := proposition_2 a⁻¹

end Proposition5

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the vector space model `V = ℝ` over `F = ℝ` is non-degenerate
and satisfies the premise of `proposition_5` with a non-zero vector.
-/
lemma elementary_arithmetic_witness :
    ∃ (a v : ℝ), (1 : ℝ) ≠ (0 : ℝ) ∧ a • v = (0 : ℝ) ∧ v ≠ (0 : ℝ) := by
  refine ⟨0, 1, one_ne_zero, ?_, one_ne_zero⟩
  exact proposition_1 (F := ℝ) (1 : ℝ)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.proposition_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.proposition_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.proposition_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_3

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.proposition_4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms proposition_4

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.proposition_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_5

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.elementary_arithmetic_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_arithmetic_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2
