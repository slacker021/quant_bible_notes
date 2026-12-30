import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.GershgorinDiskTheorem

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.GershgorinDiskTheorem
# Markdown Proof: [[Proof of Gershgorin Disk Theorem (Row and Column Forms)]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks

open scoped BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the nonzero eigenvector premise allows the zero vector to satisfy
`A.mulVec 0 = lam • 0` for an arbitrary scalar `lam` outside every Gershgorin disk.
-/
lemma gershgorin_disk_row_sensitivity_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (w : Fin 2 → ℝ),
      A.mulVec w = lam • w ∧
      ¬ (∃ j : Fin 2, ‖lam - A j j‖ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  refine ⟨A, 1, 0, ?_, ?_⟩
  · simp [A]
  · intro ⟨j, hj⟩
    fin_cases j <;> simp [A] at hj <;> linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [NormedField F]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (lam : F)
    (w : Fin n → F)
    (h_nonzero : w ≠ 0)
    (h_eigen : A.mulVec w = lam • w) : True := by
  have _ := A; have _ := lam; have _ := w; have _ := h_nonzero; have _ := h_eigen
  fail_if_success
    (have _ : ¬ (∃ j : Fin n, ‖lam - A j j‖ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ j : Fin n, ‖lam - A j j‖ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks.gershgorin_disk_row_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gershgorin_disk_row_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks
