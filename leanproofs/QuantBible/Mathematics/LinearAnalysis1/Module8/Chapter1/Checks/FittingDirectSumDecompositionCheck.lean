import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.FittingDirectSumDecomposition

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module8.Chapter1.FittingDirectSumDecomposition
# Markdown Proof: [[Proof of Fitting Direct-Sum Decomposition of a Finite-Dimensional Space]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the stabilization premise `ker (T ^ m) = ker (T ^ (m + 1))`
admits a concrete operator on `ℝ²` (`m = 1 < 2`) for which `ker (T ^ m) ≠ ker (T ^ n)`.
-/
lemma fitting_direct_sum_decomposition_sensitivity_counterexample :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (m : ℕ),
      m ≤ Module.finrank ℝ (Fin 2 → ℝ) ∧
      LinearMap.ker (T ^ Module.finrank ℝ (Fin 2 → ℝ)) ≠ LinearMap.ker (T ^ m) := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => match i with
        | 0 => x 1
        | 1 => 0
      map_add' := fun x y => by
        funext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        funext i
        fin_cases i <;> simp }
  refine ⟨T, 1, ?_, ?_⟩
  · simp
  · intro h_eq
    have h_in_2 : (![0, 1] : Fin 2 → ℝ) ∈ LinearMap.ker (T ^ Module.finrank ℝ (Fin 2 → ℝ)) := by
      rw [Module.finrank_fin_fun, LinearMap.mem_ker]
      funext i
      fin_cases i <;> simp [T, pow_succ, mul_apply_eq_comp]
    rw [h_eq, pow_one, LinearMap.mem_ker] at h_in_2
    have h := congrFun h_in_2 0
    norm_num [T] at h

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : Module.End 𝕜 V)
    (m : ℕ)
    (h_m_le : m ≤ Module.finrank 𝕜 V)
    (h_stab : LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1))) : True := by
  have _ := T
  have _ := m
  have _ := h_m_le
  have _ := h_stab
  fail_if_success
    (have _ : ¬ IsCompl (LinearMap.ker (T ^ Module.finrank 𝕜 V))
        (LinearMap.range (T ^ Module.finrank 𝕜 V)) := by aesop)
  fail_if_success
    (have _ : ¬ IsCompl (LinearMap.ker (T ^ Module.finrank 𝕜 V))
        (LinearMap.range (T ^ Module.finrank 𝕜 V)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.Checks.fitting_direct_sum_decomposition_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fitting_direct_sum_decomposition_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module8.Chapter1.Checks
