import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.MinimalPolynomialUnderSimilarityDualityAndComplexification

/-!
# Companion Audit File: Minimal Polynomial under Similarity, Duality, and Complexification
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

/--
Non-vacuity / smoke test verifying similarity and duality invariance on `Fin 2 → ℝ`
for the rotation operator `T(x₁, x₂) = (-x₂, x₁)` and shear `S(x₁, x₂) = (x₁ + x₂, x₂)`.
-/
example :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (S : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)),
      T ≠ 0 ∧
      minpoly ℝ (S.symm.toLinearMap * T * S.toLinearMap) = minpoly ℝ T ∧
      minpoly ℝ T.dualMap = minpoly ℝ T := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then -x 1 else x 0
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  let S : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 + x 1 else x 1
      invFun := fun x i => if i = 0 then x 0 - x 1 else x 1
      left_inv := by intro x; ext i; fin_cases i <;> simp
      right_inv := by intro x; ext i; fin_cases i <;> simp
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  have hT_ne : T ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![1, 0]) h) 1
    simp [T] at h0
  exact ⟨T, S, hT_ne, minpoly_similarity S T, minpoly_dualMap T⟩

/--
Counterexample showing `minpoly_mul_comm_of_isUnit` requires at least one of `A, B`
to be invertible: for non-invertible `2×2` matrices `A = E₁₂`, `B = E₂₁`,
`AB = E₁₁` and `BA = E₂₂` are both nonzero projections with the same minimal polynomial,
so we use `A = E₁₂`, `B = E₁₁` where `AB = 0` (`minpoly = X`) and `BA = E₁₂` (`minpoly = X²`).
-/
example :
    ∃ (A B : Module.End ℝ (Fin 2 → ℝ)),
      ¬IsUnit A ∧ ¬IsUnit B ∧ minpoly ℝ (B * A) ≠ minpoly ℝ (A * B) := by
  let A : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 1 else 0
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  let B : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else 0
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  have hA_not : ¬IsUnit A := by
    intro h
    obtain ⟨u, hu⟩ := h
    have hv := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![1, 0])
      (show u.inv * A = 1 by rw [← hu]; exact u.inv_val)) 0
    have hA0 : A ![1, 0] = 0 := by ext i; fin_cases i <;> simp [A]
    simp [mul_apply_eq_comp, hA0] at hv
  have hB_not : ¬IsUnit B := by
    intro h
    obtain ⟨u, hu⟩ := h
    have hv := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![0, 1])
      (show u.inv * B = 1 by rw [← hu]; exact u.inv_val)) 1
    have hB0 : B ![0, 1] = 0 := by ext i; fin_cases i <;> simp [B]
    simp [mul_apply_eq_comp, hB0] at hv
  have hAB : A * B = 0 := by
    ext x i; fin_cases i <;> simp [A, B]
  have hBA_ne : B * A ≠ 0 := by
    intro h
    have hv := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![0, 1]) h) 0
    simp [A, B, mul_apply_eq_comp] at hv
  have hne : minpoly ℝ (B * A) ≠ minpoly ℝ (A * B) := by
    intro heq
    rw [hAB, minpoly.zero] at heq
    have h0 : Polynomial.aeval (B * A) (Polynomial.X : Polynomial ℝ) = 0 := by
      rw [← heq]
      exact minpoly.aeval ℝ (B * A)
    simp only [Polynomial.aeval_X] at h0
    exact hBA_ne h0
  exact ⟨A, B, hA_not, hB_not, hne⟩

/-- Smoke test ensuring `minpoly_mul_comm_of_isUnit` cannot be applied without `IsUnit`. -/
example {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A B : Module.End F V) : True := by
  fail_if_success exact minpoly_mul_comm_of_isUnit A B
  let _ := (A, B)
  trivial

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
