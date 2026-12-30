import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.SchmidtPairCharacterizationOfPositiveSingularValues

/-!
# Audit File for: SchmidtPairCharacterizationOfPositiveSingularValues
# Markdown Proof: [[Proof of Schmidt-Pair Characterization of Positive Singular Values]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the strict positivity premise `0 < s` (taking `s = 0` and `T = 0` on `ℝ`)
-- and demonstrates that the forward direction fails when `s = 0`:
-- `0^2 = 0` is an eigenvalue of `T* T = 0`, and `v = 1 ≠ 0, w = 1 ≠ 0` happens to work,
-- whereas on `V = ℝ` and `W = {0}` with `s = 0`, `0^2 = 0` is an eigenvalue of `T* T = 0`,
-- yet no nonzero vector `w ∈ W` exists.
/--
Demonstrates that removing the strict positivity premise `0 < s` admits a concrete
counterexample to the forward implication: taking `V = ℝ`, `W = Fin 0 → ℝ` (a
zero-dimensional space), `T = 0`, and `s = 0`, the value `s^2 = 0` is an eigenvalue
of `T* T = 0`, yet no nonzero vector `w ∈ W` exists to form a Schmidt pair.
-/
lemma schmidt_pair_characterization_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 0)) (s : ℝ),
      (∃ v : ℝ, v ≠ 0 ∧ (LinearMap.adjoint T ∘ₗ T) v = (s ^ 2) • v) ∧
      ¬ (∃ (v : ℝ) (w : EuclideanSpace ℝ (Fin 0)),
          v ≠ 0 ∧
          w ≠ 0 ∧
          T v = s • w ∧
          LinearMap.adjoint T w = s • v) := by
  refine ⟨0, 0, ?_, ?_⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    simp
  · rintro ⟨_, w, _, h_w_ne, _, _⟩
    exact h_w_ne (Subsingleton.elim w 0)

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (s : ℝ)
    (h_s_pos : 0 < s) : True := by
  have _ := T
  have _ := h_s_pos
  fail_if_success
    (have _ :
      ¬ ((∃ v : V, v ≠ 0 ∧ (LinearMap.adjoint T ∘ₗ T) v = ((s ^ 2 : ℝ) : 𝕜) • v) ↔
         (∃ (v : V) (w : W),
           v ≠ 0 ∧
           w ≠ 0 ∧
           T v = ((s : ℝ) : 𝕜) • w ∧
           LinearMap.adjoint T w = ((s : ℝ) : 𝕜) • v)) := by aesop)
  fail_if_success
    (have _ :
      ¬ ((∃ v : V, v ≠ 0 ∧ (LinearMap.adjoint T ∘ₗ T) v = ((s ^ 2 : ℝ) : 𝕜) • v) ↔
         (∃ (v : V) (w : W),
           v ≠ 0 ∧
           w ≠ 0 ∧
           T v = ((s : ℝ) : 𝕜) • w ∧
           LinearMap.adjoint T w = ((s : ℝ) : 𝕜) • v)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.schmidt_pair_characterization_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schmidt_pair_characterization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
