import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.KrylovSubspaceStabilizationAndMinimalPolynomialComputation

/-!
# Audit File for: KrylovSubspaceStabilizationAndMinimalPolynomialComputation
# Markdown Proof: [[Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the uniqueness requirement in Part 3: for the zero operator on ℝ² with v = (1, 0),
-- the equation c₀ v + c₁ Tv = -T² v has infinitely many solutions (c₀ = 0, c₁ arbitrary),
-- so the polynomial X² + c₁ X is NOT the minimal polynomial (which is X).
/--
Demonstrates that without uniqueness of the Krylov relation in Part 3, the resulting
monic degree-`n` polynomial `X² + c₁ X` need not be the minimal polynomial of `T`.
-/
lemma krylov_uniqueness_sensitivity_counterexample :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (v : Fin 2 → ℝ) (c : Fin 2 → ℝ),
      (∑ j : Fin 2, c j • (T ^ (j : ℕ)) v = -(T ^ 2) v) ∧
      ¬ IsMinimalPoly T
        (Polynomial.X ^ 2 + ∑ j : Fin 2, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) := by
  let T : Module.End ℝ (Fin 2 → ℝ) := 0
  let v : Fin 2 → ℝ := ![1, 0]
  let c : Fin 2 → ℝ := ![0, 0]
  refine ⟨T, v, c, ?_, ?_⟩
  · ext i
    simp [Fin.sum_univ_two, T, v, c]
  · intro hmin
    have hX_monic : (Polynomial.X : Polynomial ℝ).Monic := Polynomial.monic_X
    have hX_ann : Polynomial.aeval T (Polynomial.X : Polynomial ℝ) = 0 := by simp [T]
    have hle := hmin.2.2 Polynomial.X hX_monic hX_ann
    simp [c, Fin.sum_univ_two, Polynomial.natDegree_X] at hle

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V) (v : V) (hn : 0 < Module.finrank F V) : True := by
  have _ := T
  have _ := v
  have _ := hn
  fail_if_success
    (have _ : ¬ (∀ u ∈ krylovSubspace T v (Module.finrank F V),
        T u ∈ krylovSubspace T v (Module.finrank F V)) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∀ u ∈ krylovSubspace T v (Module.finrank F V),
        T u ∈ krylovSubspace T v (Module.finrank F V)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Checks.krylov_uniqueness_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms krylov_uniqueness_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
