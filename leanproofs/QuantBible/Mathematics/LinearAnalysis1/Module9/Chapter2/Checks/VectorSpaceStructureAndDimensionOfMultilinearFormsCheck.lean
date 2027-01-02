import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.VectorSpaceStructureAndDimensionOfMultilinearForms

/-!
# Checks for Vector Space Structure and Dimension of Multilinear Forms

Hypothesis-sensitivity counterexamples and smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter2.Checks

/-- Smoke test: `β(x, y) = x 0 * y 1` is an element of `multilinearFormsSubmodule ℚ (Fin 2 → ℚ) 2`
and evaluates to `1` on `(e₀, e₁)`. -/
theorem witness_eval :
    let β : (Fin 2 → Fin 2 → ℚ) → ℚ := fun v => v 0 0 * v 1 1
    let e0 : Fin 2 → ℚ := fun j => if j = 0 then 1 else 0
    let e1 : Fin 2 → ℚ := fun j => if j = 1 then 1 else 0
    β ∈ multilinearFormsSubmodule ℚ (Fin 2 → ℚ) 2 ∧ β ![e0, e1] = 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro u k
    fin_cases k
    · refine ⟨fun v w => by simp [add_mul], fun c v => by simp [smul_eq_mul, mul_assoc]⟩
    · refine ⟨fun v w => by simp [mul_add], fun c v => by simp [smul_eq_mul]; ring⟩
  · norm_num

/-- Counterexample: a non-multilinear function `f(x, y) = x 0 + y 0` is not in
`multilinearFormsSubmodule ℚ (Fin 2 → ℚ) 2`. -/
theorem counterexample_additive_not_multilinear :
    ∃ f : (Fin 2 → Fin 2 → ℚ) → ℚ, f ∉ multilinearFormsSubmodule ℚ (Fin 2 → ℚ) 2 := by
  refine ⟨fun v => v 0 0 + v 1 0, ?_⟩
  intro hf
  have h0 := (hf (fun _ _ => 1) 0).map_zero
  norm_num at h0

#guard_msgs (drop info) in
#print axioms witness_eval
#guard_msgs (drop info) in
#print axioms counterexample_additive_not_multilinear

end QuantBible.LinearAnalysis1.Module9.Chapter2.Checks
