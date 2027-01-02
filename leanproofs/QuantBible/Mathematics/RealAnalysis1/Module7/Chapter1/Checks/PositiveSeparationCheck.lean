import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.PositiveSeparation

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.PositiveSeparation
# Markdown Proof: [[Proof of the Positive Separation Between Disjoint Compact and Closed Sets]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the closedness hypothesis on F: take K = {0} and F = {x ∈ ℝ¹ | 0 < x 0 < 1}.
-- Both are non-empty, K is compact, K and F are disjoint, yet inf d(K, F) = 0.
/--
Demonstrates that removing the closedness hypothesis on `F` allows disjoint non-empty
sets `K` (compact) and `F` (non-closed) in `ℝ¹` with zero infimum distance.
-/
lemma positive_separation_sensitivity_counterexample :
    ∃ (K F : Set (EuclideanSpace ℝ (Fin 1))),
      K.Nonempty ∧ F.Nonempty ∧ IsCompact K ∧ Disjoint K F ∧ ¬ IsClosed F ∧
      sInf {r : ℝ | ∃ x ∈ K, ∃ y ∈ F, r = dist x y} = 0 := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let F : Set (EuclideanSpace ℝ (Fin 1)) := {v | 0 < v 0 ∧ v 0 < 1}
  set S : Set ℝ := {r : ℝ | ∃ x ∈ K, ∃ y ∈ F, r = dist x y}
  have hK_ne : K.Nonempty := Set.singleton_nonempty 0
  let mid : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 / 2 : ℝ))
  have hF_ne : F.Nonempty := ⟨mid, by norm_num [F, mid]⟩
  have hK_compact : IsCompact K := isCompact_singleton
  have h_disj : Disjoint K F := by
    refine Set.disjoint_left.mpr ?_
    intro x hxK hxF
    rw [Set.mem_singleton_iff] at hxK
    subst hxK
    have : (0 : ℝ) < 0 := hxF.1
    linarith
  have hS_ne : S.Nonempty := ⟨dist 0 mid, 0, Set.mem_singleton 0, mid, by norm_num [F, mid], rfl⟩
  have hS_lb : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro r ⟨x, _, y, _, rfl⟩
    exact dist_nonneg
  have h_inf_eq : sInf S = 0 := by
    refine le_antisymm ?_ (le_csInf hS_ne hS_lb)
    by_contra h_pos
    push Not at h_pos
    let ε : ℝ := min (sInf S) 1 / 2
    have hε_pos : 0 < ε := by
      have : 0 < min (sInf S) 1 := lt_min h_pos one_pos
      dsimp only [ε]; linarith
    have hε_lt_one : ε < 1 := by
      have : min (sInf S) 1 ≤ 1 := min_le_right _ _
      dsimp only [ε]; linarith
    have hε_lt_inf : ε < sInf S := by
      have : min (sInf S) 1 ≤ sInf S := min_le_left _ _
      dsimp only [ε]; linarith
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => ε)
    have hyF : y ∈ F := ⟨hε_pos, hε_lt_one⟩
    have h_dist : dist (0 : EuclideanSpace ℝ (Fin 1)) y = ε := by
      calc
        dist (0 : EuclideanSpace ℝ (Fin 1)) y = ‖y‖ := by simp
        _ = √(∑ i : Fin 1, ‖y i‖ ^ 2) := EuclideanSpace.norm_eq y
        _ = √(ε ^ 2) := by simp [y, abs_of_pos hε_pos]
        _ = ε := Real.sqrt_sq (le_of_lt hε_pos)
    have h_mem : ε ∈ S := ⟨0, Set.mem_singleton 0, y, hyF, h_dist.symm⟩
    have h_le : sInf S ≤ ε := csInf_le ⟨0, hS_lb⟩ h_mem
    linarith
  have hF_not_closed : ¬ IsClosed F := by
    intro hF_closed
    have h_pos := positive_separation_compact_closed K F hK_ne hF_ne hK_compact hF_closed h_disj
    linarith
  exact ⟨K, F, hK_ne, hF_ne, hK_compact, h_disj, hF_not_closed, h_inf_eq⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m : ℕ}
    (K F : Set (EuclideanSpace ℝ (Fin m)))
    (hK_ne : K.Nonempty)
    (hF_ne : F.Nonempty)
    (hK_compact : IsCompact K)
    (hF_closed : IsClosed F)
    (h_disj : Disjoint K F) : True := by
  have _ := K
  have _ := F
  have _ := hK_ne
  have _ := hF_ne
  have _ := hK_compact
  have _ := hF_closed
  have _ := h_disj
  fail_if_success
    (have _ : sInf {r : ℝ | ∃ x ∈ K, ∃ y ∈ F, r = dist x y} = 0 := by aesop)
  fail_if_success
    (have _ : sInf {r : ℝ | ∃ x ∈ K, ∃ y ∈ F, r = dist x y} = 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks.positive_separation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_separation_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks
