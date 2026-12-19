-- Zone 1: Targeted Imports (Granular Mathlib modules only)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 4 (Continuity)
# Chapter: Chapter 2 — Properties of Continuous Functions
# Target: Proposition: Local Neighborhood Boundedness
# Markdown Proof: [[Proof of Local Neighborhood Boundedness]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4
  (ISBN: 978-0070542358).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes local neighborhood boundedness for pointwise continuous functions:
for `E : Set ℝ`, `f : ℝ → ℝ`, and `a ∈ E`, if `f` is ε-δ continuous at `a` on `E`,
then there exist `δ > 0` and `M > 0` such that `|f x| ≤ M` for every `x ∈ E`
satisfying `|x - a| < δ`.
-/
theorem local_neighborhood_boundedness
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (h_cont : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) :
    ∃ δ > 0, ∃ M > 0, ∀ x ∈ E, |x - a| < δ → |f x| ≤ M := by
  -- Milestone 1: Fix the tolerance `ε₀ = 1 > 0` and obtain a corresponding radius `δ₀ > 0`.
  obtain ⟨δ₀, hδ₀_pos, h_bound⟩ := h_cont 1 (by norm_num)
  -- Milestone 2: Confirm that `a` belongs to the relative neighborhood `E ∩ (a - δ₀, a + δ₀)`.
  have _ha_in_nbhd : a ∈ E ∧ |a - a| < δ₀ := ⟨ha, by simpa only [sub_self, abs_zero] using hδ₀_pos⟩
  -- Milestone 3: Define the strictly positive bound `M := |f a| + 1`.
  let M : ℝ := |f a| + 1
  have hM_pos : 0 < M := by
    have h_abs_nonneg : 0 ≤ |f a| := abs_nonneg (f a)
    dsimp [M]
    linarith
  refine ⟨δ₀, hδ₀_pos, M, hM_pos, ?_⟩
  intro x hxE h_dist
  -- Milestone 4: Apply ε-δ continuity and the reverse triangle inequality.
  have h_diff : |f x - f a| < 1 := h_bound x hxE h_dist
  have h_rev : |f x| - |f a| ≤ |f x - f a| := abs_sub_abs_le_abs_sub (f x) (f a)
  calc
    |f x| = (|f x| - |f a|) + |f a| := by ring
    _ ≤ |f x - f a| + |f a| := by linarith
    _ ≤ 1 + |f a| := by linarith
    _ = M := by dsimp [M]; ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all parameters and premises of `local_neighborhood_boundedness` are jointly
satisfiable by the non-constant identity function on `Set.univ` at `a = 0`.
-/
lemma local_neighborhood_boundedness_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) := by
  refine ⟨Set.univ, fun x => x, 0, Set.mem_univ 0, ⟨0, Set.mem_univ 0⟩, ?_, ?_⟩
  · refine ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, ?_⟩
    norm_num
  · intro ε hε
    exact ⟨ε, hε, fun x _ h_dist => h_dist⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.local_neighborhood_boundedness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_neighborhood_boundedness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.local_neighborhood_boundedness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_neighborhood_boundedness_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
