import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.DecreasingChainOfRanges

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.DecreasingChainOfRanges
# Markdown Proof: [[Proof of Decreasing Chain and Stabilization of Ranges of Operator Powers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that in Proposition 2, dropping the stabilization hypothesis
-- `range (T ^ m) = range (T ^ (m + 1))` allows a concrete operator where
-- `range (T ^ k) ≠ range (T ^ m)` for `k > m`.
/--
Demonstrates that without the hypothesis `range (T ^ m) = range (T ^ (m + 1))`,
the conclusion `range (T ^ (m + 1)) = range (T ^ m)` fails for a concrete
operator on `Fin 3 → ℝ`.
-/
lemma range_stabilization_sensitivity_counterexample :
    ∃ (T : Module.End ℝ (Fin 3 → ℝ)) (m : ℕ),
      LinearMap.range (T ^ m) ≠ LinearMap.range (T ^ (m + 1)) := by
  let T : Module.End ℝ (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 1, 0, x 2]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  refine ⟨T, 0, ?_⟩
  intro h_eq
  have h_mem : (![0, 1, 0] : Fin 3 → ℝ) ∈ LinearMap.range (T ^ (0 : ℕ)) := by
    exact ⟨![0, 1, 0], by simp⟩
  rw [h_eq] at h_mem
  rcases h_mem with ⟨v, hv⟩
  have h1 := congr_fun hv 1
  simp [T] at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : Module.End 𝔽 V)
    (m : ℕ)
    (h_eq : LinearMap.range (T ^ m) = LinearMap.range (T ^ (m + 1))) : True := by
  have _ := T
  have _ := m
  have _ := h_eq
  fail_if_success
    (have _ : ¬ (∀ k : ℕ, m ≤ k → LinearMap.range (T ^ k) = LinearMap.range (T ^ m)) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∀ k : ℕ, m ≤ k → LinearMap.range (T ^ k) = LinearMap.range (T ^ m)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.range_stabilization_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_stabilization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
