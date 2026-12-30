import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.PrimaryDecompositionTheorem

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.PrimaryDecompositionTheorem
# Markdown Proof: [[Proof of Primary Decomposition via Coprime Polynomial Factorization]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping pairwise coprimality breaks direct sum independence:
-- taking `T = 0` on `ℂ` and `q = ![X, X]`, the product `p = X^2` annihilates `T`,
-- yet `W 0 = W 1 = ⊤`, so `W` is not independent (`¬ iSupIndep W`).
/--
Demonstrates that pairwise coprimality is necessary in the Primary Decomposition Theorem:
for `T = 0` on `ℂ` and `q = ![X, X]`, `p = X^2` annihilates `T`, but the subspaces
`W i = ker (q i (T))` are both `⊤` and hence fail to be independent.
-/
lemma primary_decomposition_noncoprime_counterexample :
    ∃ (T : Module.End ℂ ℂ) (q : Fin 2 → ℂ[X]),
      (∀ i : Fin 2, 0 < (q i).natDegree) ∧
      Polynomial.aeval T (∏ i : Fin 2, q i) = 0 ∧
      ¬ iSupIndep (fun i : Fin 2 => LinearMap.ker (Polynomial.aeval T (q i))) := by
  let T : Module.End ℂ ℂ := 0
  let q : Fin 2 → ℂ[X] := ![Polynomial.X, Polynomial.X]
  refine ⟨T, q, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [q]
  · rw [Fin.prod_univ_two]
    simp [T, q]
  · intro hindep
    rw [iSupIndep_def] at hindep
    have hdisj := hindep 0
    have h1_mem0 : (1 : ℂ) ∈ LinearMap.ker (Polynomial.aeval T (q 0)) := by
      simp [T, q]
    have h1_mem1 : (1 : ℂ) ∈ ⨆ j ≠ (0 : Fin 2), LinearMap.ker (Polynomial.aeval T (q j)) := by
      apply Submodule.mem_iSup_of_mem (1 : Fin 2)
      apply Submodule.mem_iSup_of_mem (by decide : (1 : Fin 2) ≠ 0)
      simp [T, q]
    have h0 : (1 : ℂ) = 0 := (Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨h1_mem0, h1_mem1⟩)
    exact one_ne_zero h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (q : Fin 2 → F[X]) : True := by
  have _ := T
  have _ := q
  fail_if_success
    (have _ : ¬ (iSupIndep (fun i : Fin 2 => LinearMap.ker (Polynomial.aeval T (q i)))) := by
      aesop)
  fail_if_success
    (have _ : ¬ (iSupIndep (fun i : Fin 2 => LinearMap.ker (Polynomial.aeval T (q i)))) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.primary_decomposition_noncoprime_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms primary_decomposition_noncoprime_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
