-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Their Limits
# Target: Theorem: Convergence via Complementary Parity Subsequences
# Markdown Proof: [[Proof of Theorem Involving Odd and Even-Indexed Sequences]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Core Definitions

/--
The ε-N definition of convergence for a real sequence `{x_n}` to a limit `A ∈ ℝ`:
for every `ε > 0`, there exists `N ∈ ℕ` such that `|x n - A| < ε` for all `n > N`.
-/
def ParityConvergesTo (x : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, n > N → |x n - A| < ε

-- Zone 5: Primary Target Theorem

/--
Theorem: Convergence via Complementary Parity Subsequences.
A sequence `{x_n}` of real numbers converges to `A ∈ ℝ` if and only if both
its even-indexed subsequence `{x_{2n}}` and its odd-indexed subsequence
`{x_{2n+1}}` converge to `A`.
-/
theorem convergence_via_parity_subsequences
    (x : ℕ → ℝ)
    (A : ℝ) :
    ParityConvergesTo x A ↔
      ParityConvergesTo (fun n => x (2 * n)) A ∧
      ParityConvergesTo (fun n => x (2 * n + 1)) A := by
  constructor
  · -- Necessity: assume lim x_n = A.
    intro hx
    constructor
    · -- Even-indexed subsequence: for k > N, 2 * k > N.
      intro ε hε
      rcases hx ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro k hk
      apply hN (2 * k)
      omega
    · -- Odd-indexed subsequence: for k > N, 2 * k + 1 > N.
      intro ε hε
      rcases hx ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro k hk
      apply hN (2 * k + 1)
      omega
  · -- Sufficiency: assume lim x_{2n} = A and lim x_{2n+1} = A.
    rintro ⟨heven, hodd⟩
    intro ε hε
    rcases heven ε hε with ⟨N₁, hN₁⟩
    rcases hodd ε hε with ⟨N₂, hN₂⟩
    -- Unified threshold index N := max (2 * N₁) (2 * N₂ + 1).
    let N : ℕ := max (2 * N₁) (2 * N₂ + 1)
    refine ⟨N, ?_⟩
    intro n hn
    have hn_even : N ≥ 2 * N₁ := le_max_left _ _
    have hn_odd : N ≥ 2 * N₂ + 1 := le_max_right _ _
    by_cases hpar : n % 2 = 0
    · -- Case 1: n is even, write n = 2 * k.
      have hk_eq : n = 2 * (n / 2) := by omega
      have hk_gt : n / 2 > N₁ := by omega
      rw [hk_eq]
      exact hN₁ (n / 2) hk_gt
    · -- Case 2: n is odd, write n = 2 * k + 1.
      have hk_eq : n = 2 * (n / 2) + 1 := by omega
      have hk_gt : n / 2 > N₂ := by omega
      rw [hk_eq]
      exact hN₂ (n / 2) hk_gt

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `convergence_via_parity_subsequences` are jointly
satisfiable by a constant sequence `x_n = 1` converging to `A = 1`.
-/
lemma convergence_via_parity_subsequences_witness :
    ∃ (x : ℕ → ℝ) (A : ℝ),
      ParityConvergesTo x A ∧
      ParityConvergesTo (fun n => x (2 * n)) A ∧
      ParityConvergesTo (fun n => x (2 * n + 1)) A := by
  refine ⟨fun _ => 1, 1, ?_, ?_, ?_⟩
  · intro ε hε
    exact ⟨0, fun _ _ => by simp [hε]⟩
  · intro ε hε
    exact ⟨0, fun _ _ => by simp [hε]⟩
  · intro ε hε
    exact ⟨0, fun _ _ => by simp [hε]⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.convergence_via_parity_subsequences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms convergence_via_parity_subsequences

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.convergence_via_parity_subsequences_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms convergence_via_parity_subsequences_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
