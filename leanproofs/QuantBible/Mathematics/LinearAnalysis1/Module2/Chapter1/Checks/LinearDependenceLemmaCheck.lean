import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.LinearDependenceLemma

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module2.Chapter1.LinearDependenceLemma
# Markdown Proof: [[Proof of the Linear Dependence Lemma]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter1.Checks

open QuantBible.LinearAnalysis1.Module2.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the linear dependence hypothesis admits the standard basis
`![(1, 0), (0, 1)]` in `ℝ × ℝ`, for which no index lies in the span of the preceding vectors.
-/
lemma linear_dependence_lemma_sensitivity_counterexample :
    ∃ (v : Fin 2 → ℝ × ℝ),
      LinearIndependent ℝ v ∧
      ¬ (∃ k : Fin 2, v k ∈ Submodule.span ℝ (v '' {j : Fin 2 | j < k})) := by
  let v : Fin 2 → ℝ × ℝ := fun
    | ⟨0, _⟩ => (1, 0)
    | ⟨1, _⟩ => (0, 1)
  refine ⟨v, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha i
    simp [Fin.sum_univ_succ, v] at ha
    fin_cases i
    · exact ha.1
    · exact ha.2
  · rintro ⟨k, hk⟩
    fin_cases k
    · change v 0 ∈ Submodule.span ℝ (v '' {j : Fin 2 | j < 0}) at hk
      have h_empty : v '' {j : Fin 2 | j < 0} = ∅ := by
        ext x
        simp
      rw [h_empty, Submodule.span_empty, Submodule.mem_bot] at hk
      have h_fst := congr_arg Prod.fst hk
      norm_num [v] at h_fst
    · change v 1 ∈ Submodule.span ℝ (v '' {j : Fin 2 | j < 1}) at hk
      have h_set : v '' {j : Fin 2 | j < 1} = {v 0} := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          fin_cases j
          · simp
          · norm_num at hj
        · rintro rfl
          exact ⟨0, by norm_num, rfl⟩
      rw [h_set, Submodule.mem_span_singleton] at hk
      obtain ⟨c, hc⟩ := hk
      have h_snd := congr_arg Prod.snd hc
      norm_num [v] at h_snd

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V : Type*}
    [Field 𝕜]
    [AddCommGroup V]
    [Module 𝕜 V]
    {m : ℕ}
    (v : Fin m → V)
    (h_dep : ¬ LinearIndependent 𝕜 v) : True := by
  have _ := v
  have _ := h_dep
  fail_if_success
    (have _ :
      ¬ (∃ k : Fin m,
          v k ∈ Submodule.span 𝕜 (v '' {j : Fin m | j < k}) ∧
          Submodule.span 𝕜 (v '' {j : Fin m | j ≠ k}) = Submodule.span 𝕜 (Set.range v)) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ (∃ k : Fin m,
          v k ∈ Submodule.span 𝕜 (v '' {j : Fin m | j < k}) ∧
          Submodule.span 𝕜 (v '' {j : Fin m | j ≠ k}) = Submodule.span 𝕜 (Set.range v)) := by
      simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.Checks.linear_dependence_lemma_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_dependence_lemma_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module2.Chapter1.Checks
