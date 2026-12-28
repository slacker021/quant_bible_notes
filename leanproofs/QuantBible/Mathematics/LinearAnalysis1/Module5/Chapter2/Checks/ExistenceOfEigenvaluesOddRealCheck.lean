import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceOfEigenvaluesOddReal

/-!
# Audit Checks for Existence of Eigenvalues on Odd-Dimensional Real Vector Spaces

Counterexample and `fail_if_success` smoke test verifying necessity of the odd-dimension
hypothesis over `ℝ`: on the even-dimensional space `ℝ × ℝ`, the quarter-turn rotation
`T(x, y) = (-y, x)` has no real eigenvalue.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks

/--
Counterexample showing the odd-dimension hypothesis is necessary over `ℝ`:
on `ℝ × ℝ` (`dim = 2`, even), the rotation `T(x, y) = (-y, x)` has no real eigenvalue.
-/
theorem counterexample_even_dim_real_no_eigenvalue :
    let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (-p.2, p.1)
        map_add' := by intro p q; ext <;> simp [add_comm]
        map_smul' := by intro r p; ext <;> simp }
    ¬ Odd (Module.finrank ℝ (ℝ × ℝ)) ∧
      ¬ ∃ (lam : ℝ) (v : ℝ × ℝ), v ≠ 0 ∧ T v = lam • v := by
  intro T
  refine ⟨?_, ?_⟩
  · have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      simp [Module.finrank_prod]
    rw [hdim]
    decide
  · rintro ⟨lam, ⟨x, y⟩, hv_ne, hv_eig⟩
    have h1 : -y = lam * x := by
      simpa [T] using congrArg Prod.fst hv_eig
    have h2 : x = lam * y := by
      simpa [T] using congrArg Prod.snd hv_eig
    have hsq : (lam ^ 2 + 1) * y = 0 := by
      rw [h2] at h1
      linarith
    have hpos : 0 < lam ^ 2 + 1 := by nlinarith
    have hy : y = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hpos)
    have hx : x = 0 := by rw [h2, hy, mul_zero]
    exact hv_ne (by ext <;> assumption)

/-- Smoke test ensuring `Odd (Module.finrank ℝ (ℝ × ℝ))` fails. -/
example : ¬ Odd (Module.finrank ℝ (ℝ × ℝ)) := by
  fail_if_success decide
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    simp [Module.finrank_prod]
  rw [hdim]
  decide

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks
