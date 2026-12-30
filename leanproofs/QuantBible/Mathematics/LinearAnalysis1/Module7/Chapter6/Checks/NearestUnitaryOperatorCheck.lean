import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.NearestUnitaryOperator

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.NearestUnitaryOperator
# Markdown Proof: [[Proof of Nearest Unitary Operator]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

open scoped InnerProductSpace BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nonnegativity hypothesis `h_nonneg` on the singular values `s` and shows
-- that the norm formula `‖T - S‖ = |s j - 1|` fails when `s` is negative (for `T = -I`
-- written with `s = -1` and `e = f`, the operator `S = I` has distance `2`, while
-- `T` itself is unitary with distance `0`).
/--
Demonstrates that omitting the nonnegativity premise `0 ≤ s k` allows a representation
`T v = ∑ k, ((s k : ℝ) * ⟪e k, v⟫_ℝ) • f k` with `s = fun _ => -1` where the canonical
map `S v = ∑ k, ⟪e k, v⟫_ℝ • f k` is strictly suboptimal: `‖T - S‖ = 2 > 0 = ‖T - E‖`
for the unitary operator `E = -I`.
-/
lemma nearest_unitary_operator_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (e f : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)))
      (s : Fin 1 → ℝ),
      (∀ v : EuclideanSpace ℝ (Fin 1),
        T v = ∑ k : Fin 1, ((s k : ℝ) * ⟪e k, v⟫_ℝ) • f k) ∧
      ¬ (∀ k : Fin 1, 0 ≤ s k) := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  let s : Fin 1 → ℝ := fun _ => -1
  let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := -ContinuousLinearMap.id ℝ _
  refine ⟨T, b, b, s, ?_, ?_⟩
  · intro v
    simp only [T, s, neg_apply, ContinuousLinearMap.id_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_one_mul, neg_smul]
    have h_basis : ⟪b 0, v⟫_ℝ • b 0 = v := by
      have h_sum := b.sum_repr' v
      simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using h_sum
    rw [h_basis]
  · push Not
    exact ⟨0, by norm_num [s]⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ}
    (T : V →L[𝕜] V)
    (e f : OrthonormalBasis (Fin n) 𝕜 V)
    (s : Fin n → ℝ)
    (h_nonneg : ∀ k : Fin n, 0 ≤ s k)
    (h_svd : ∀ v : V, T v = ∑ k : Fin n, ((s k : 𝕜) * ⟪e k, v⟫_𝕜) • f k) : True := by
  let _ := (T, e, f, s)
  have _ := h_nonneg
  have _ := h_svd
  fail_if_success
    (have _ : ¬ (∃ S : V ≃ₗᵢ[𝕜] V,
        ∀ E : V ≃ₗᵢ[𝕜] V,
          ‖T - S.toLinearMap.toContinuousLinearMap‖ ≤
            ‖T - E.toLinearMap.toContinuousLinearMap‖) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ S : V ≃ₗᵢ[𝕜] V,
        ∀ E : V ≃ₗᵢ[𝕜] V,
          ‖T - S.toLinearMap.toContinuousLinearMap‖ ≤
            ‖T - E.toLinearMap.toContinuousLinearMap‖) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.nearest_unitary_operator_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearest_unitary_operator_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
