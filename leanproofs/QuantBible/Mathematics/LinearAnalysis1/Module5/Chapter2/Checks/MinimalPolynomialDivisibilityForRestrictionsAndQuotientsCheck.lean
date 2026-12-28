-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.MinimalPolynomialDivisibilityForRestrictionsAndQuotients

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks

open Polynomial
open QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

/--
Counterexample showing `T`-invariance of `U` is essential: the swap operator on `Fin 2 → ℝ`
does not preserve `U = {x | x 1 = 0}`, so `T.restrict` is not even well-typed without `hU`.
-/
example :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (U : Submodule ℝ (Fin 2 → ℝ)),
      ¬ (∀ u ∈ U, T u ∈ U) := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 1 else x 0
      map_add' := fun x y => by funext i; fin_cases i <;> simp
      map_smul' := fun c x => by funext i; fin_cases i <;> simp }
  let U : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {x | x 1 = 0}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; simp_all
      smul_mem' := by intro c x hx; simp_all }
  refine ⟨T, U, ?_⟩
  intro hU
  have he0 : (![1, 0] : Fin 2 → ℝ) ∈ U := by simp [U]
  have hTe0 := hU _ he0
  simp [T, U] at hTe0

/--
Smoke test verifying that `minpoly_restrict_dvd` cannot be invoked without `hU`.
-/
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V) (U : Submodule F V) (hU : ∀ u ∈ U, T u ∈ U) :
    minpoly F (T.restrict hU) ∣ minpoly F T := by
  fail_if_success exact (minimal_polynomial_divisibility_for_restrictions_and_quotients T U).1
  exact (minimal_polynomial_divisibility_for_restrictions_and_quotients T U hU).1

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks
