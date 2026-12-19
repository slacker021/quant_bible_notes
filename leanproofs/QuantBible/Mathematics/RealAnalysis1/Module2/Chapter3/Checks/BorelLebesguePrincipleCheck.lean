import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.BorelLebesguePrinciple

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.BorelLebesguePrinciple
# Markdown Proof: [[Proof of the Borel-Lebesgue Principle]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

private lemma finset_nat_bdd (s : Finset ℕ) : ∃ N : ℕ, ∀ n ∈ s, n ≤ N := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s' _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨max a N, fun n hn => by
      rcases Finset.mem_insert.mp hn with rfl | hn'
      · exact le_max_left _ _
      · exact le_trans (hN n hn') (le_max_right _ _)⟩

/--
Demonstrates that replacing the closed interval `[0, 1]` with the open interval `(0, 1)`
admits an open-interval cover `U n = (1 / (n + 2), 1)` with no finite subcover.
-/
lemma open_interval_no_fin_cover_counterexample :
    ∃ (U : ℕ → Set ℝ),
      (∀ n : ℕ, ∃ α β : ℝ, U n = Set.Ioo α β) ∧
      (Set.Ioo (0 : ℝ) 1 ⊆ ⋃ n : ℕ, U n) ∧
      ¬ (∃ s : Finset ℕ, Set.Ioo (0 : ℝ) 1 ⊆ ⋃ n ∈ s, U n) := by
  refine ⟨fun n => Set.Ioo (1 / ((n : ℝ) + 2)) 1, ?_, ?_, ?_⟩
  · intro n
    exact ⟨1 / ((n : ℝ) + 2), 1, rfl⟩
  · intro x hx
    obtain ⟨n, hn_pos, _, hn_lt⟩ :=
      Chapter2.exists_nat_inv_lt x hx.1
    refine Set.mem_iUnion.mpr ⟨n, ?_, hx.2⟩
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have h_inv_le : 1 / ((n : ℝ) + 2) < 1 / (n : ℝ) := by
      exact one_div_lt_one_div_of_lt hn_real_pos (by linarith)
    exact lt_trans h_inv_le hn_lt
  · rintro ⟨s, hs⟩
    obtain ⟨N, hN_max⟩ := finset_nat_bdd s
    let x : ℝ := 1 / ((N : ℝ) + 3)
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      linarith
    obtain ⟨n, hn_mem, hx_Un⟩ := Set.mem_iUnion₂.mp (hs hx_mem)
    have hn_le : n ≤ N := hN_max n hn_mem
    have hn_le_real : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le
    have h_lt : 1 / ((N : ℝ) + 3) < 1 / ((n : ℝ) + 2) := by
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith [hx_Un.1]

/--
Demonstrates that replacing the bounded closed interval `[a, b]` with the unbounded
closed ray `[1, ∞)` admits an open-interval cover `U n = (0, n + 2)` with no finite subcover.
-/
lemma unbounded_ray_no_fin_cover_counterexample :
    ∃ (U : ℕ → Set ℝ),
      (∀ n : ℕ, ∃ α β : ℝ, U n = Set.Ioo α β) ∧
      (Set.Ici (1 : ℝ) ⊆ ⋃ n : ℕ, U n) ∧
      ¬ (∃ s : Finset ℕ, Set.Ici (1 : ℝ) ⊆ ⋃ n ∈ s, U n) := by
  refine ⟨fun n => Set.Ioo 0 ((n : ℝ) + 2), ?_, ?_, ?_⟩
  · intro n
    exact ⟨0, (n : ℝ) + 2, rfl⟩
  · intro x hx
    have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
    obtain ⟨m, hm_gt⟩ := exists_nat_gt x
    refine Set.mem_iUnion.mpr ⟨m, hx_pos, ?_⟩
    linarith
  · rintro ⟨s, hs⟩
    obtain ⟨N, hN_max⟩ := finset_nat_bdd s
    let x : ℝ := (N : ℝ) + 2
    have hx_mem : x ∈ Set.Ici (1 : ℝ) := by
      change (1 : ℝ) ≤ (N : ℝ) + 2
      linarith
    obtain ⟨n, hn_mem, hx_Un⟩ := Set.mem_iUnion₂.mp (hs hx_mem)
    have hn_le : n ≤ N := hN_max n hn_mem
    have hn_le_real : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le
    linarith [hx_Un.2]

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    {ι : Type*}
    (a b : ℝ)
    (U : ι → Set ℝ)
    (h_open : ∀ i : ι, ∃ α β : ℝ, U i = Set.Ioo α β)
    (h_cover : Set.Icc a b ⊆ ⋃ i : ι, U i) : True := by
  have _ := h_open
  have _ := h_cover
  fail_if_success (have _ : ¬ (∃ s : Finset ι, Set.Icc a b ⊆ ⋃ i ∈ s, U i) := by aesop)
  fail_if_success (have _ : ¬ (∃ s : Finset ι, Set.Icc a b ⊆ ⋃ i ∈ s, U i) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.open_interval_no_fin_cover_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms open_interval_no_fin_cover_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.unbounded_ray_no_fin_cover_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_ray_no_fin_cover_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks
