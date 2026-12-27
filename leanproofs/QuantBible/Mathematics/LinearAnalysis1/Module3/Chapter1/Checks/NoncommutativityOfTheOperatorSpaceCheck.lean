import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.NoncommutativityOfTheOperatorSpace

/-!
# Audit File for: NoncommutativityOfTheOperatorSpace
# Markdown Proof: [[Proof of Noncommutativity of the Operator Space in Dimension Exceeding One]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1.Checks

open QuantBible.LinearAnalysis1.Module3.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the dimension hypothesis `1 < Module.finrank 𝔽 V` and exhibits the
-- one-dimensional space `V = Fin 1 → ℝ`, on which all linear operators commute.
/--
Demonstrates that removing the hypothesis `1 < dim V` admits a concrete
finite-dimensional real vector space (`ℝ¹`) on which every pair of linear
operators commutes under composition.
-/
lemma noncommutativity_of_the_operator_space_sensitivity_counterexample :
    Module.finrank ℝ (Fin 1 → ℝ) ≤ 1 ∧
    ∀ (S T : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)), S.comp T = T.comp S := by
  refine ⟨by rw [Module.finrank_fin_fun], ?_⟩
  intro S T
  apply LinearMap.ext
  intro x
  funext i
  have h_i : i = 0 := Subsingleton.elim i 0
  subst h_i
  have hx : x = x 0 • (![1] : Fin 1 → ℝ) := by
    ext j
    have h_j : j = 0 := Subsingleton.elim j 0
    subst h_j
    simp
  have hS : S x = x 0 • S ![1] := by
    conv_lhs => rw [hx]
    exact S.map_smul (x 0) ![1]
  have hT : T x = x 0 • T ![1] := by
    conv_lhs => rw [hx]
    exact T.map_smul (x 0) ![1]
  have hS_unit : S (T ![1]) = T ![1] 0 • S ![1] := by
    have hTeq : T ![1] = T ![1] 0 • (![1] : Fin 1 → ℝ) := by
      ext j
      have h_j : j = 0 := Subsingleton.elim j 0
      subst h_j
      simp
    conv_lhs => rw [hTeq]
    exact S.map_smul (T ![1] 0) ![1]
  have hT_unit : T (S ![1]) = S ![1] 0 • T ![1] := by
    have hSeq : S ![1] = S ![1] 0 • (![1] : Fin 1 → ℝ) := by
      ext j
      have h_j : j = 0 := Subsingleton.elim j 0
      subst h_j
      simp
    conv_lhs => rw [hSeq]
    exact T.map_smul (S ![1] 0) ![1]
  change S (T x) 0 = T (S x) 0
  rw [hT, S.map_smul, hS_unit, hS, T.map_smul, hT_unit]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (h_dim : 1 < Module.finrank 𝔽 V) : True := by
  have _ := h_dim
  fail_if_success
    (have _ : ¬ (∃ (S T : V →ₗ[𝔽] V), S.comp T ≠ T.comp S) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ (S T : V →ₗ[𝔽] V), S.comp T ≠ T.comp S) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.Checks.noncommutativity_of_the_operator_space_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noncommutativity_of_the_operator_space_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter1.Checks
