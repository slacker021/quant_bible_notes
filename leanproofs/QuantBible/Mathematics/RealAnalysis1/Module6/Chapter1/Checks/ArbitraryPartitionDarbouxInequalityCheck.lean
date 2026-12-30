import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.ArbitraryPartitionDarbouxInequality

/-!
# Audit File for: ArbitraryPartitionDarbouxInequality
# Module: RealAnalysis1.Module6.Chapter1.ArbitraryPartitionDarbouxInequality
# Markdown Proof: [[Proof of the Arbitrary Partition Darboux Inequality]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the boundedness premises (`h_bdd_below`, `h_bdd_above`) and exhibits a concrete
-- unbounded function on `[0, 1]` satisfying the interval and partition premises for which
-- boundedness fails.
/--
Demonstrates that removing the upper-boundedness premise admits a concrete function
on `[0, 1]` with valid partitions `{0, 1}` where `BddAbove (f '' Set.Icc 0 1)` fails.
-/
lemma arbitrary_partition_darboux_inequality_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (P₁ P₂ : Finset ℝ),
      a < b ∧
      (∀ x ∈ P₁, x ∈ Set.Icc a b) ∧ a ∈ P₁ ∧ b ∈ P₁ ∧
      (∀ x ∈ P₂, x ∈ Set.Icc a b) ∧ a ∈ P₂ ∧ b ∈ P₂ ∧
      ¬ BddAbove (f '' Set.Icc a b) := by
  refine ⟨fun x => if x = 0 then 0 else x⁻¹, 0, 1, {0, 1}, {0, 1}, by norm_num,
    ?_, by simp, by simp, ?_, by simp, by simp, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  · rintro ⟨M, hM⟩
    let n : ℕ := Nat.ceil (max M 1) + 1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos _
    have hx_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    have hx_le : (n : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have h_val : (fun x : ℝ => if x = 0 then 0 else x⁻¹) (n : ℝ)⁻¹ = n := by
      simp [ne_of_gt hx_pos]
    have h_le : (n : ℝ) ≤ M := by
      rw [← h_val]
      exact hM ⟨(n : ℝ)⁻¹, ⟨le_of_lt hx_pos, hx_le⟩, rfl⟩
    have h_gt : M < (n : ℝ) := by
      have h1 : M ≤ max M 1 := le_max_left M 1
      have h2 : max M 1 ≤ (Nat.ceil (max M 1) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max M 1) : ℝ) < (n : ℝ) := by
        dsimp [n]; push_cast; linarith
      linarith
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (P₁ P₂ : Finset ℝ)
    (h_order : a < b)
    (h_bdd_below : BddBelow (f '' Set.Icc a b))
    (h_bdd_above : BddAbove (f '' Set.Icc a b))
    (h_P₁_sub : ∀ x ∈ P₁, x ∈ Set.Icc a b)
    (h_P₁_a : a ∈ P₁)
    (h_P₁_b : b ∈ P₁)
    (h_P₂_sub : ∀ x ∈ P₂, x ∈ Set.Icc a b)
    (h_P₂_a : a ∈ P₂)
    (h_P₂_b : b ∈ P₂) : True := by
  have _ : a < b ∧ BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b) ∧
      (∀ x ∈ P₁, x ∈ Set.Icc a b) ∧ a ∈ P₁ ∧ b ∈ P₁ ∧
      (∀ x ∈ P₂, x ∈ Set.Icc a b) ∧ a ∈ P₂ ∧ b ∈ P₂ :=
    ⟨h_order, h_bdd_below, h_bdd_above, h_P₁_sub, h_P₁_a, h_P₁_b, h_P₂_sub, h_P₂_a, h_P₂_b⟩
  fail_if_success
    (have _ : ¬ (lowerDarbouxSum f P₁ ≤ upperDarbouxSum f P₂) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.arbitrary_partition_darboux_inequality_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arbitrary_partition_darboux_inequality_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
