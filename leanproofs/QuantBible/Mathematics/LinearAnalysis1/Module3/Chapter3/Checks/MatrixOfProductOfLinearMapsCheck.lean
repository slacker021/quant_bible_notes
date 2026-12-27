import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.MatrixOfProductOfLinearMaps

/-!
# Audit & Counterexample File: Matrix of a Product of Linear Maps
# Target Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.MatrixOfProductOfLinearMaps`
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks

/--
Verifies that matrix multiplication order is essential: for the witness linear maps `T` and `S`
on `ℝ²`, `M(S ∘ T)` is distinct from the reversed product `M(T) * M(S)`.
-/
lemma matrix_product_order_counterexample :
    ∃ (T S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      let b := Pi.basisFun ℝ (Fin 2)
      LinearMap.toMatrix b b (S.comp T) ≠
        LinearMap.toMatrix b b T * LinearMap.toMatrix b b S := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0 + x 1, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp; ring
        · simp }
  let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y => ![2 * y 0, y 0 - y 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp; ring
        · simp; ring }
  refine ⟨T, S, ?_⟩
  intro b h_eq
  have h00 := congrFun (congrFun h_eq 0) 0
  norm_num [T, S, b, Matrix.mul_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply] at h00

/--
Poison-pill smoke test verifying that basic automation cannot refute
`matrix_of_product_of_linear_maps`.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {U V W : Type*}
    [AddCommGroup U] [Module 𝔽 U]
    [AddCommGroup V] [Module 𝔽 V]
    [AddCommGroup W] [Module 𝔽 W]
    {m n p : ℕ}
    (bU : Module.Basis (Fin p) 𝔽 U)
    (bV : Module.Basis (Fin n) 𝔽 V)
    (bW : Module.Basis (Fin m) 𝔽 W)
    (T : U →ₗ[𝔽] V)
    (S : V →ₗ[𝔽] W) :
    LinearMap.toMatrix bU bW (S.comp T) =
      LinearMap.toMatrix bV bW S * LinearMap.toMatrix bU bV T := by
  fail_if_success rfl
  exact matrix_of_product_of_linear_maps bU bV bW T S

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks.matrix_product_order_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_product_order_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks
