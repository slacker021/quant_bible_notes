import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.GramMatrixCharacterizationOfPositiveOperators

/-!
# Audit File for: Module7.Chapter3.GramMatrixCharacterizationOfPositiveOperators
# Markdown Proof: [[Proof of Gram-Matrix Characterization of Positive Operators.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that removing positivity (taking T = -id on ℝ²) yields a symmetric operator
-- that admits no Gram-vector representation.
/--
Demonstrates that a symmetric operator failing non-negativity admits no Gram-vector
representation with respect to the standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)`.
-/
lemma gram_matrix_characterization_sensitivity_counterexample :
    ∃ (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      ¬ (∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
          ∀ j k : Fin 2, ⟪T (e k), e j⟫_ℝ = ⟪v k, v j⟫_ℝ) := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨e, -LinearMap.id, ?_, ?_⟩
  · intro x y
    change ⟪-x, y⟫_ℝ = ⟪x, -y⟫_ℝ
    rw [inner_neg_left, inner_neg_right]
  · intro ⟨v, h_gram⟩
    have h_00 := h_gram 0 0
    have h_lhs : ⟪(-(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin 2)))) (e 0), e 0⟫_ℝ = -1 := by
      change ⟪-e 0, e 0⟫_ℝ = -1
      rw [inner_neg_left, real_inner_self_eq_norm_sq, e.orthonormal.1 0]
      norm_num
    rw [h_lhs] at h_00
    have h_rhs : 0 ≤ ⟪v 0, v 0⟫_ℝ := real_inner_self_nonneg
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝔽 V)
    (T : V →ₗ[𝔽] V)
    (h_n : 0 < n) : True := by
  have _ := (e, T)
  have _ := h_n
  fail_if_success
    (have _ : ¬ ((T.IsSymmetric ∧ ∀ v : V, 0 ≤ RCLike.re ⟪T v, v⟫_𝔽) ↔
      ∃ v : Fin n → V, ∀ j k : Fin n, ⟪T (e k), e j⟫_𝔽 = ⟪v k, v j⟫_𝔽) := by aesop)
  fail_if_success
    (have _ : ¬ ((T.IsSymmetric ∧ ∀ v : V, 0 ≤ RCLike.re ⟪T v, v⟫_𝔽) ↔
      ∃ v : Fin n → V, ∀ j k : Fin n, ⟪T (e k), e j⟫_𝔽 = ⟪v k, v j⟫_𝔽) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.gram_matrix_characterization_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_matrix_characterization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
