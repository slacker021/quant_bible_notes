import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.CauchyCantorPrinciple

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.CauchyCantorPrinciple
# Markdown Proof: [[Proof of the Cauchy-Cantor Principle]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that replacing closed intervals `[a n, b n]` with open intervals
`(a n, b n)` admits the nested sequence `(0, 1 / (n + 1))`, whose intersection
is empty.
-/
lemma cauchy_cantor_open_interval_counterexample :
    ∃ (a b : ℕ → ℝ),
      (∀ n : ℕ, a n < b n) ∧
      (∀ n : ℕ, a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, b (n + 1) ≤ b n) ∧
      (⋂ n : ℕ, Set.Ioo (a n) (b n)) = ∅ := by
  refine ⟨fun _ => 0, fun n => 1 / ((n : ℝ) + 1), ?_, ?_, ?_, ?_⟩
  · intro n
    have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact one_div_pos.mpr h_pos
  · intro _
    exact le_rfl
  · intro n
    have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_le : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    exact one_div_le_one_div_of_le h_pos h_le
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx0 : x ∈ Set.Ioo (0 : ℝ) (1 / ((0 : ℕ) + 1 : ℝ)) := Set.mem_iInter.mp hx 0
    have hx_pos : 0 < x := hx0.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx_pos
    have hxn : x ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) := Set.mem_iInter.mp hx n
    linarith [hxn.2]

/--
Demonstrates that removing the vanishing-length premise from
`cauchy_cantor_principle_unique` admits the constant nested sequence `[0, 1]`,
whose intersection contains multiple distinct points.
-/
lemma cauchy_cantor_nonunique_counterexample :
    ∃ (a b : ℕ → ℝ),
      (∀ n : ℕ, a n ≤ b n) ∧
      (∀ n : ℕ, a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, b (n + 1) ≤ b n) ∧
      ¬ (∃! c : ℝ, c ∈ ⋂ n : ℕ, Set.Icc (a n) (b n)) := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro _
    norm_num
  · intro _
    exact le_rfl
  · intro _
    exact le_rfl
  · rintro ⟨c, _, hc_unique⟩
    have h0 : (0 : ℝ) ∈ ⋂ n : ℕ, Set.Icc (0 : ℝ) 1 := by
      refine Set.mem_iInter.mpr (fun _ => ⟨le_rfl, by norm_num⟩)
    have h1 : (1 : ℝ) ∈ ⋂ n : ℕ, Set.Icc (0 : ℝ) 1 := by
      refine Set.mem_iInter.mpr (fun _ => ⟨by norm_num, le_rfl⟩)
    have h0_eq : (0 : ℝ) = c := hc_unique 0 h0
    have h1_eq : (1 : ℝ) = c := hc_unique 1 h1
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (a b : ℕ → ℝ)
    (h_nonempty : ∀ n : ℕ, a n ≤ b n)
    (h_left : ∀ n : ℕ, a n ≤ a (n + 1))
    (h_right : ∀ n : ℕ, b (n + 1) ≤ b n)
    (h_vanish : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, b n - a n < ε) : True := by
  have _ := h_nonempty
  have _ := h_left
  have _ := h_right
  have _ := h_vanish
  fail_if_success
    (have _ : ¬ (⋂ n : ℕ, Set.Icc (a n) (b n)).Nonempty := by aesop)
  fail_if_success
    (have _ : ¬ (⋂ n : ℕ, Set.Icc (a n) (b n)).Nonempty := by linarith)
  fail_if_success
    (have _ : ¬ (∃! c : ℝ, c ∈ ⋂ n : ℕ, Set.Icc (a n) (b n)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! c : ℝ, c ∈ ⋂ n : ℕ, Set.Icc (a n) (b n)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.cauchy_cantor_open_interval_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_cantor_open_interval_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.cauchy_cantor_nonunique_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_cantor_nonunique_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks
