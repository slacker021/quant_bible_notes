import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.AlgebraicOperationsOnBoundedSets

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.AlgebraicOperationsOnBoundedSets
# Markdown Proof: [[Proof of Algebraic Operations on Bounded Sets]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the non-negativity premises from `sup_minkowski_mul`
admits `A = {-2, 1}` and `B = {-2, 1}`, for which `sSup A * sSup B = 1` whereas
`(-2) * (-2) = 4 ∈ A * B`, so `sSup (A * B) ≠ sSup A * sSup B`.
-/
lemma sup_minkowski_mul_negative_counterexample :
    ∃ (A B : Set ℝ),
      A.Nonempty ∧
      B.Nonempty ∧
      BddAbove A ∧
      BddAbove B ∧
      sSup (Set.image2 (· * ·) A B) ≠ sSup A * sSup B := by
  let A : Set ℝ := {-2, 1}
  have hA_ne : A.Nonempty := ⟨1, Or.inr rfl⟩
  have hA_bdd : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro x (rfl | rfl) <;> norm_num
  have hA_sup : sSup A = 1 := by
    apply le_antisymm
    · exact csSup_le hA_ne (by rintro x (rfl | rfl) <;> norm_num)
    · exact le_csSup hA_bdd (Or.inr rfl)
  have hAA_bdd : BddAbove (Set.image2 (· * ·) A A) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  refine ⟨A, A, hA_ne, hA_ne, hA_bdd, hA_bdd, ?_⟩
  have h4_mem : (4 : ℝ) ∈ Set.image2 (· * ·) A A := ⟨-2, Or.inl rfl, -2, Or.inl rfl, by norm_num⟩
  have h4_le : (4 : ℝ) ≤ sSup (Set.image2 (· * ·) A A) := le_csSup hAA_bdd h4_mem
  rw [hA_sup]
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (A B : Set ℝ)
    (hA_ne : A.Nonempty)
    (hB_ne : B.Nonempty)
    (hA_bdd : BddAbove A)
    (hB_bdd : BddAbove B)
    (hA_nonneg : ∀ a ∈ A, 0 ≤ a)
    (hB_nonneg : ∀ b ∈ B, 0 ≤ b) : True := by
  have _ := hA_ne
  have _ := hB_ne
  have _ := hA_bdd
  have _ := hB_bdd
  have _ := hA_nonneg
  have _ := hB_nonneg
  fail_if_success (have _ : ¬ (sSup (Set.image2 (· * ·) A B) = sSup A * sSup B) := by aesop)
  fail_if_success (have _ : ¬ (sSup (Set.image2 (· * ·) A B) = sSup A * sSup B) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.sup_minkowski_mul_negative_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sup_minkowski_mul_negative_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
