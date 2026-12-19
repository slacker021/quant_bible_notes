import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.GeneralLimitPropertiesBase

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.GeneralLimitPropertiesBase
# Markdown Proof: [[Proof of General Limit Properties]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the `IsFilterBase B` hypothesis from `theorem3_limit_unique`
allows a single function to converge to two distinct limits (`0` and `1`) over the
non-filter-base family `B = {{0}, {1}}` on `ℕ`.
-/
lemma non_filter_base_nonunique_limit_counterexample :
    ∃ (B : Set (Set ℕ)) (f : ℕ → ℝ) (A₁ A₂ : ℝ),
      ¬ IsFilterBase B ∧
      TendstoOverBase B f A₁ ∧
      TendstoOverBase B f A₂ ∧
      A₁ ≠ A₂ := by
  let B : Set (Set ℕ) := {{0}, {1}}
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else 1
  have h_not_fb : ¬ IsFilterBase B := by
    intro hB
    rcases hB.2.2 {0} (by simp [B]) {1} (by simp [B]) with ⟨s, hs, hsub⟩
    rcases hB.2.1 s hs with ⟨x, hx⟩
    have hx_inter := hsub hx
    simp at hx_inter
  have h_lim₀ : TendstoOverBase B f 0 := by
    intro ε hε
    refine ⟨{0}, by simp [B], ?_⟩
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simpa [f] using hε
  have h_lim₁ : TendstoOverBase B f 1 := by
    intro ε hε
    refine ⟨{1}, by simp [B], ?_⟩
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simpa [f] using hε
  exact ⟨B, f, 0, 1, h_not_fb, h_lim₀, h_lim₁, by norm_num⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    {X : Type*}
    (B : Set (Set X))
    (f : X → ℝ)
    (A₁ A₂ : ℝ)
    (hB : IsFilterBase B)
    (h₁ : TendstoOverBase B f A₁)
    (h₂ : TendstoOverBase B f A₂) : True := by
  have _ := hB
  have _ := h₁
  have _ := h₂
  fail_if_success (have _ : A₁ ≠ A₂ := by aesop)
  fail_if_success (have _ : A₁ ≠ A₂ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks.non_filter_base_nonunique_limit_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms non_filter_base_nonunique_limit_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks
