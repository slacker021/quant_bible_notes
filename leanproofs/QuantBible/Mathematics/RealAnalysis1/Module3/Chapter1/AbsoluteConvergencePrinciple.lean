-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.CauchyCriterionSeries
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Series
# Target: Theorem: Absolute Convergence Principle
# Markdown Proof: [[Proof of Theorem of Absolute Convergence]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Supporting Definitions

/-- A real series `∑ a_n` is absolutely convergent if `∑ |a_n|` converges. -/
def AbsolutelyConvergent (a : ℕ → ℝ) : Prop :=
  SeriesConverges (fun n => |a n|)

-- Zone 4: Primary Target Theorem

/--
Theorem: Absolute Convergence Principle.
If the series of absolute values `∑ |a_n|` converges, then the original series `∑ a_n` converges.
-/
theorem absolute_convergence_principle (a : ℕ → ℝ) (h_abs : AbsolutelyConvergent a) :
    SeriesConverges a := by
  rw [cauchy_criterion_series]
  have h_cauchy_abs : IsCauchySeries (fun n => |a n|) :=
    (cauchy_criterion_series (fun n => |a n|)).mp h_abs
  intro ε hε
  obtain ⟨N, hN⟩ := h_cauchy_abs ε hε
  refine ⟨N, ?_⟩
  intro n m hn hnm
  have h_step1 : ∑ k ∈ Finset.Icc n m, |a k| < ε := by
    have h_nonneg : 0 ≤ ∑ k ∈ Finset.Icc n m, |a k| :=
      Finset.sum_nonneg (fun k _ => abs_nonneg (a k))
    have h_abs_eq : abs (∑ k ∈ Finset.Icc n m, |a k|) = ∑ k ∈ Finset.Icc n m, |a k| :=
      abs_of_nonneg h_nonneg
    rw [← h_abs_eq]
    exact hN n m hn hnm
  have h_step2 : |∑ k ∈ Finset.Icc n m, a k| ≤ ∑ k ∈ Finset.Icc n m, |a k| :=
    Finset.abs_sum_le_sum_abs a (Finset.Icc n m)
  exact lt_of_le_of_lt h_step2 h_step1

-- Zone 5: Non-Vacuity and Non-Degeneracy Witness Lemma

/-- Certifies that the premises of `absolute_convergence_principle` are jointly satisfiable. -/
lemma absolute_convergence_principle_witness :
    ∃ a : ℕ → ℝ, AbsolutelyConvergent a ∧ SeriesConverges a := by
  let a : ℕ → ℝ := fun _ => 0
  have h_abs : AbsolutelyConvergent a := by
    unfold AbsolutelyConvergent
    rw [cauchy_criterion_series]
    intro ε hε
    refine ⟨0, ?_⟩
    intro n m _ _
    simp [a, hε]
  have h_conv : SeriesConverges a := absolute_convergence_principle a h_abs
  exact ⟨a, h_abs, h_conv⟩

-- Zone 6: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.absolute_convergence_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absolute_convergence_principle

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
