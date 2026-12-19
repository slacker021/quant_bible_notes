import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ParitySubsequences

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ParitySubsequences
# Markdown Proof: [[Proof of Theorem Involving Odd and Even-Indexed Sequences]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that requiring the even and odd subsequences to converge to the *same*
limit `A` is essential: the alternating sequence `x_n = (-1)^n` satisfies
`x_{2n} → 1` and `x_{2n+1} → -1`, yet fails to converge to any `A ∈ ℝ`.
-/
lemma parity_subsequences_distinct_limits_counterexample :
    ∃ x : ℕ → ℝ,
      ParityConvergesTo (fun n => x (2 * n)) 1 ∧
      ParityConvergesTo (fun n => x (2 * n + 1)) (-1) ∧
      ¬ (∃ A : ℝ, ParityConvergesTo x A) := by
  let x : ℕ → ℝ := fun n => if n % 2 = 0 then 1 else -1
  refine ⟨x, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨0, fun k _ => ?_⟩
    simp [x, hε]
  · intro ε hε
    refine ⟨0, fun k _ => ?_⟩
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp [x, hmod, hε]
  · rintro ⟨A, hA⟩
    rcases hA 1 (by norm_num) with ⟨N, hN⟩
    have heven := hN (2 * (N + 1)) (by omega)
    have hodd := hN (2 * (N + 1) + 1) (by omega)
    have hmod_even : (2 * (N + 1)) % 2 = 0 := by omega
    have hmod_odd : (2 * (N + 1) + 1) % 2 = 1 := by omega
    simp [x, hmod_even] at heven
    simp [x, hmod_odd] at hodd
    have h1 : |1 - A| < 1 := heven
    have h2 : |-1 - A| < 1 := hodd
    rw [abs_lt] at h1 h2
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (x : ℕ → ℝ)
    (A : ℝ)
    (heven : ParityConvergesTo (fun n => x (2 * n)) A)
    (hodd : ParityConvergesTo (fun n => x (2 * n + 1)) A) : True := by
  have _ := heven
  have _ := hodd
  fail_if_success (have _ : ¬ ParityConvergesTo x A := by aesop)
  fail_if_success (have _ : ¬ ParityConvergesTo x A := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.parity_subsequences_distinct_limits_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parity_subsequences_distinct_limits_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
