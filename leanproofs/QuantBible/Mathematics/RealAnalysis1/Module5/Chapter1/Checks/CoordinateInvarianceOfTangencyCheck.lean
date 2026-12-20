import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.CoordinateInvarianceOfTangency

/-!
# Audit Checks for Coordinate Invariance of Tangency

Provides:
1. A hypothesis-sensitivity counterexample demonstrating that dropping the
   orthogonality (isometry) assumption on the linear map `R` breaks preservation
   of the Euclidean deviation norm.
2. A poison-pill smoke test verifying that standard automated solvers cannot
   derive a contradiction from the theorem hypotheses.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

/-- Sensitivity counterexample: if the linear map `L` is not an isometry
(for example, scaling `L(x) = 2 * x` on `ℝ`), the deviation norm is not
preserved even though `r(t) = t^2 + t` is differentiable at `t₀ = 0` with
nonzero derivative `v₀ = 1`. -/
theorem sensitivity_counterexample_non_isometric :
    ∃ (r : ℝ → ℝ) (t₀ : ℝ) (v₀ : ℝ) (L : ℝ →ₗ[ℝ] ℝ) (b : ℝ) (h : ℝ),
      HasDerivAt r v₀ t₀ ∧
      v₀ ≠ 0 ∧
      ‖(L (r (t₀ + h)) + b) - ((L (r t₀) + b) + h • L v₀)‖ ≠
      ‖r (t₀ + h) - (r t₀ + h • v₀)‖ := by
  refine ⟨fun t => t ^ 2 + t, 0, 1, (2 : ℝ) • LinearMap.id, 3, 1, ?_, by norm_num, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => t) (1 : ℝ) 0 := hasDerivAt_id 0
    have hsum : HasDerivAt (fun t : ℝ => t ^ 2 + t) (2 * (0 : ℝ) + 1) 0 := h1.add h2
    simpa using hsum
  · norm_num

/-- Smoke test ensuring that automated solvers cannot derive `False` from the
hypotheses of `coordinate_invariance_of_tangency`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ → E) (t₀ : ℝ) (v₀ : E) (R : E ≃ₗᵢ[ℝ] E) (b : E)
    (hr : HasDerivAt r v₀ t₀) (hv₀ : v₀ ≠ 0) :
    ¬ (R v₀ = 0) := by
  fail_if_success linarith
  exact (coordinate_invariance_of_tangency r t₀ v₀ R b hr hv₀).2.1

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.sensitivity_counterexample_non_isometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sensitivity_counterexample_non_isometric

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
