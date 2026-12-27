-- Zone 1: Targeted Imports
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 4 - Polynomials / Chapter 1
# Target: Existence of a Real Zero for Odd-Degree Real Polynomials
# Markdown Proof: [[Proof of Existence of a Real Zero for Odd-Degree Real Polynomials]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 4 (978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1
  via Mathlib's canonical `Polynomial ℝ`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

-- Zone 5: Primary Target Theorem

/--
Existence of a Real Zero for Odd-Degree Real Polynomials:
Every real polynomial `p : Polynomial ℝ` of odd degree `p.natDegree` has at least one real root.
-/
theorem odd_degree_real_zero
    (p : Polynomial ℝ)
    (h_odd : Odd p.natDegree) :
    ∃ x : ℝ, p.eval x = 0 := by
  have h_deg_pos : 0 < p.natDegree := by
    rcases h_odd with ⟨k, hk⟩
    omega
  have h_ne : p ≠ 0 := by
    intro h_zero
    rw [h_zero, natDegree_zero] at h_deg_pos
    omega
  have h_lc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h_ne
  suffices h_pos_case :
      ∀ q : Polynomial ℝ, Odd q.natDegree → 0 < q.leadingCoeff → ∃ x : ℝ, q.eval x = 0 by
    rcases lt_or_gt_of_ne h_lc_ne with h_lt | h_gt
    · have h_odd_neg : Odd (-p).natDegree := by simpa [natDegree_neg] using h_odd
      have h_lc_neg : 0 < (-p).leadingCoeff := by simpa [leadingCoeff_neg] using h_lt
      rcases h_pos_case (-p) h_odd_neg h_lc_neg with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      simpa [eval_neg] using hx
    · exact h_pos_case p h_odd h_gt
  intro q h_q_odd h_q_lc
  have h_q_deg : 0 < q.natDegree := by
    rcases h_q_odd with ⟨k, hk⟩
    omega
  have h_q_deg_pos : 0 < q.degree := q.natDegree_pos_iff_degree_pos.mp h_q_deg
  have h_top : Filter.Tendsto (fun x : ℝ => q.eval x) Filter.atTop Filter.atTop :=
    q.tendsto_atTop_of_leadingCoeff_nonneg h_q_deg_pos h_q_lc.le
  have h_bot : Filter.Tendsto (fun x : ℝ => q.eval x) Filter.atBot Filter.atBot := by
    have h_comp_deg : (q.comp (-X)).degree = q.degree := by
      rw [degree_comp, degree_neg, degree_X, mul_one]
      rw [degree_neg, degree_X]; norm_num
    have h_comp_lc : (q.comp (-X)).leadingCoeff = -q.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; norm_num),
          leadingCoeff_neg, leadingCoeff_X, h_q_odd.neg_one_pow, mul_neg, mul_one]
    have h_comp_bot :
        Filter.Tendsto (fun x : ℝ => (q.comp (-X)).eval x) Filter.atTop Filter.atBot :=
      (q.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos (h_comp_deg ▸ h_q_deg_pos)
        (by rw [h_comp_lc]; linarith)
    have h_eq : (fun x : ℝ => q.eval x) = (fun x : ℝ => (q.comp (-X)).eval (-x)) := by
      funext x
      simp [eval_comp]
    rw [h_eq]
    exact h_comp_bot.comp Filter.tendsto_neg_atBot_atTop
  obtain ⟨b, hb⟩ := (h_top.eventually (Filter.eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨a, ha⟩ := (h_bot.eventually (Filter.eventually_le_atBot (0 : ℝ))).exists
  by_cases hab : a ≤ b
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab q.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx⟩
  · have hba : b ≤ a := le_of_not_ge hab
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hba q.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `odd_degree_real_zero` is instantiated by the non-degenerate witness
`p(X) = X^3 + X - 2` over `ℝ`, which has odd degree `3` and real root `x = 1`.
-/
lemma odd_degree_real_zero_witness :
    ∃ (p : Polynomial ℝ) (x : ℝ),
      p.natDegree = 3 ∧
      Odd p.natDegree ∧
      p.eval x = 0 := by
  refine ⟨X ^ 3 + X - C 2, 1, ?_, ?_, ?_⟩
  · compute_degree!
  · have h_deg : (X ^ 3 + X - C 2 : Polynomial ℝ).natDegree = 3 := by compute_degree!
    rw [h_deg]
    exact ⟨1, by omega⟩
  · simp [eval_sub, eval_add, eval_pow, eval_X, eval_C]
    norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.odd_degree_real_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms odd_degree_real_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.odd_degree_real_zero_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms odd_degree_real_zero_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
