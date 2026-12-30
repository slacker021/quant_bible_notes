import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.CommutativityCriterionForPositiveProductsAndPositivePowers

/-!
# Audit File for: CommutativityCriterionForPositiveProductsAndPositivePowers
# Markdown Proof: [[Proof of Commutativity Criterion for Positive Products and Positive Powers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the commutativity premise `S * T = T * S` and exhibits two positive operators
-- on `ℝ²` whose product is not positive.
/--
Demonstrates that without commutativity, the product of two positive operators on
`ℝ²` need not be positive.
-/
lemma positive_product_noncommutative_counterexample :
    ∃ (S T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      S.IsPositive ∧
      T.IsPositive ∧
      S * T ≠ T * S ∧
      ¬ (S * T).IsPositive := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![2 * x 0, x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [mul_left_comm] }
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0 + x 1, x 0 + x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }
  have hS_pos : S.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · intro x
      simp [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hT_pos : T.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · intro x
      simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 + x 1)]
  have h_not_comm : S * T ≠ T * S := by
    intro h
    have h1 : (S * T) (WithLp.toLp 2 ![1, 0]) 1 = (T * S) (WithLp.toLp 2 ![1, 0]) 1 := by
      rw [h]
    norm_num [S, T] at h1
  have h_not_pos : ¬ (S * T).IsPositive := by
    intro hST
    exact h_not_comm ((commutativity_criterion_for_positive_products S T hS_pos hT_pos).mp hST)
  exact ⟨S, T, hS_pos, hT_pos, h_not_comm, h_not_pos⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (S T : V →ₗ[𝕜] V)
    (hS : S.IsPositive)
    (hT : T.IsPositive) : True := by
  have _ := hS
  have _ := hT
  fail_if_success
    (have _ : ¬ ((S * T).IsPositive ↔ S * T = T * S) := by aesop)
  fail_if_success
    (have _ : ¬ ((S * T).IsPositive ↔ S * T = T * S) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.positive_product_noncommutative_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_product_noncommutative_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
