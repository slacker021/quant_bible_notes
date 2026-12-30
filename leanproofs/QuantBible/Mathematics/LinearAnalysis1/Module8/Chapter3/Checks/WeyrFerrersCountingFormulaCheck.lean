import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.WeyrFerrersCountingFormula

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.WeyrFerrersCountingFormula
# Markdown Proof: [[Proof of Weyr-Ferrers Counting Formula for Jordan Block Sizes]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the Jordan-basis condition (`h_jordan_s`) for `k = 0` vs `k = 1`:
-- demonstrates that the cumulative block count formula requires `1 ≤ k`,
-- because at `k = 0` the natural-number expression `k - 1` collapses to `0`
-- and the difference `finrank (ker S^0) - finrank (ker S^0) = 0` fails to count
-- a non-empty Jordan block `J_1(0)`.
/--
Demonstrates that removing the lower bound `1 ≤ k` causes the cumulative
block count difference formula to fail on the zero operator on `ℂ`, where
`c_0(0, 0) = 1` whereas `dim ker 0^0 - dim ker 0^0 = 0`.
-/
lemma weyr_ferrers_sensitivity_counterexample :
    ∃ (α : Fin 1 → ℂ) (s : Fin 1 → ℕ),
      (∀ i, 1 ≤ s i) ∧
      (cumulativeBlockCount α s 0 0 : ℤ) ≠
        (Module.finrank ℂ (LinearMap.ker ((0 : ℂ →ₗ[ℂ] ℂ) ^ 0)) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker ((0 : ℂ →ₗ[ℂ] ℂ) ^ (0 - 1))) : ℤ) := by
  refine ⟨fun _ => 0, fun _ => 1, fun _ => le_rfl, ?_⟩
  have hc : cumulativeBlockCount (fun _ : Fin 1 => (0 : ℂ)) (fun _ : Fin 1 => 1) 0 0 = 1 := by
    simp [cumulativeBlockCount]
  rw [hc]
  simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (p : ℕ)
    (α : Fin p → ℂ)
    (s : Fin p → ℕ)
    (lam : ℂ) (k : ℕ) (hk : 1 ≤ k) : True := by
  have _ := (T, α, s, lam)
  have _ := hk
  fail_if_success
    (have _ : (cumulativeBlockCount α s lam k : ℤ) ≠
        (Module.finrank ℂ (LinearMap.ker ((T - lam • LinearMap.id) ^ k)) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker ((T - lam • LinearMap.id) ^ (k - 1))) : ℤ) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks.weyr_ferrers_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyr_ferrers_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks
