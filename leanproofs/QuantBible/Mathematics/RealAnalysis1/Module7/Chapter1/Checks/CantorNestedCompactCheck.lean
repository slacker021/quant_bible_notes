import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.CantorNestedCompact

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.CantorNestedCompact
# Markdown Proof: [[Proof of Cantor's Nested Compact Sets Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the compactness premise and exhibits the nested sequence of non-empty closed
-- unbounded rays K_n = {x ∈ ℝ^1 | n ≤ x_0}, whose intersection is empty.
/--
Demonstrates that removing the compactness hypothesis admits a nested sequence of
non-empty subsets of $\mathbb{R}^1$ with an empty intersection.
-/
lemma cantor_nested_compact_sensitivity_counterexample :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin 1)),
      (∀ n, (K n).Nonempty) ∧
      Antitone K ∧
      ¬ (∀ n, IsCompact (K n)) ∧
      ⋂ n, K n = ∅ := by
  let K : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun n => {x : EuclideanSpace ℝ (Fin 1) | (n : ℝ) ≤ x 0}
  have h_nonempty : ∀ n, (K n).Nonempty := by
    intro n
    exact ⟨WithLp.toLp 2 (fun _ : Fin 1 => (n : ℝ)), by simp [K]⟩
  have h_nested : Antitone K := by
    intro i j hij x hx
    simp only [K, Set.mem_ofPred_eq] at hx ⊢
    exact le_trans (Nat.cast_le.mpr hij) hx
  have h_empty : ⋂ n, K n = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt (x 0)
    exact ⟨n, not_le_of_gt hn⟩
  refine ⟨K, h_nonempty, h_nested, ?_, h_empty⟩
  intro h_compact
  have h_ne := cantor_nested_compact_nonempty K h_nonempty h_compact h_nested
  rw [h_empty] at h_ne
  exact Set.not_nonempty_empty h_ne

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m : ℕ}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin m)))
    (h_nonempty : ∀ n, (K n).Nonempty)
    (h_compact : ∀ n, IsCompact (K n))
    (h_nested : Antitone K) : True := by
  have _ := K
  have _ := h_nonempty
  have _ := h_compact
  have _ := h_nested
  fail_if_success
    (have _ : ⋂ n, K n = ∅ := by aesop)
  fail_if_success
    (have _ : ⋂ n, K n = ∅ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks.cantor_nested_compact_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cantor_nested_compact_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks
