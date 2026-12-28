-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.RankTightUpperBoundOnDistinctEigenvalues

/-!
# Companion Audit Checks: Rank-Tight Upper Bound on Distinct Eigenvalues
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

/--
Counterexample demonstrating that dropping `Function.Injective lam` breaks the bound:
on `ℝ`, the zero operator has `finrank (range 0) = 0`, yet `lam = ![0, 0]` lists `2 > 1 + 0`
eigenvalues (with repetition).
-/
lemma counterexample_without_distinct_eigenvalues :
    ∃ (T : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (lam : Fin 2 → ℝ) (v : Fin 2 → (Fin 1 → ℝ)),
      (∀ k : Fin 2, v k ≠ 0) ∧
      (∀ k : Fin 2, T (v k) = lam k • v k) ∧
      ¬ (2 ≤ 1 + Module.finrank ℝ (LinearMap.range T)) := by
  let T : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := 0
  let lam : Fin 2 → ℝ := ![0, 0]
  let v : Fin 2 → (Fin 1 → ℝ) := ![fun _ => 1, fun _ => 1]
  refine ⟨T, lam, v, ?_, ?_, ?_⟩
  · intro k h
    have := congr_fun h 0
    fin_cases k <;> simp [v] at this
  · intro k
    fin_cases k <;> ext i <;> fin_cases i <;> simp [T, lam, v]
  · have h_range : LinearMap.range T = ⊥ := LinearMap.range_zero
    rw [h_range, finrank_bot]
    omega

/--
Smoke test verifying that the strengthened claim `m ≤ finrank (range T)` (dropping the `+ 1`)
is false and cannot be proved directly from the witness.
-/
example : True := by
  fail_if_success
    have : ∀ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (lam : Fin 3 → ℝ) (v : Fin 3 → (Fin 3 → ℝ)),
        Function.Injective lam →
        (∀ k : Fin 3, v k ≠ 0) →
        (∀ k : Fin 3, T (v k) = lam k • v k) →
        3 ≤ Module.finrank ℝ (LinearMap.range T) := by
      intro T lam v hd hn he
      exact rank_tight_upper_bound_on_distinct_eigenvalues T 3 lam v hd hn he
  trivial

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
