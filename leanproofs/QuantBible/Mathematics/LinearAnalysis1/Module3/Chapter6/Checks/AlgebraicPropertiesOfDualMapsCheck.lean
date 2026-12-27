import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.AlgebraicPropertiesOfDualMaps

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Audit & Checks for Algebraic Properties of Dual Maps
# Related Proof File:
  `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.AlgebraicPropertiesOfDualMaps`
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

/--
Verifies that the dual-map order-reversal property cannot be silently replaced by
order-preserving composition `(S ∘ₗ T)' = S' ∘ₗ T'`: there exist explicit linear maps
`S, T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)` such that `(S.comp T).dualMap ≠ S.dualMap.comp T.dualMap`.
-/
theorem dual_map_comp_order_matters :
    ∃ (S T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      (S.comp T).dualMap ≠ S.dualMap.comp T.dualMap := by
  let S : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x => ![x 1, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x => ![0, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  refine ⟨S, T, ?_⟩
  intro h_eq
  let φ : Module.Dual ℚ (Fin 2 → ℚ) :=
    { toFun := fun x => x 0
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  have h_val := congr_arg (fun f => f φ ![1, 0]) h_eq
  norm_num [S, T, φ] at h_val

/--
Smoke test ensuring automated solvers cannot derive a contradiction from the premises of
`dual_map_add`.
-/
example (F : Type*) [Field F] (V W : Type*) [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (S T : V →ₗ[F] W) :
    (S + T).dualMap = S.dualMap + T.dualMap := by
  fail_if_success
    have : (S + T).dualMap ≠ S.dualMap + T.dualMap := by aesop
  exact dual_map_add S T

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks.dual_map_comp_order_matters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_comp_order_matters

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
