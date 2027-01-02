import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.VectorSpaceStructureOfBilinearForms

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

/-!
# Checks for Vector Space Structure of Bilinear Forms and Linear-Bilinear Triviality

Hypothesis-sensitivity counterexamples and smoke tests.
-/

namespace QuantBible.LinearAnalysis1.Module9.Chapter1.Checks

/-- Hypothesis-sensitivity counterexample (dropping linearity on `V × V`):
`α(x, y) = x * y` on `ℚ × ℚ` is bilinear and nonzero. -/
theorem counterexample_drop_linearity :
    ∃ α : ℚ × ℚ → ℚ, IsBilinearForm ℚ α ∧ α ≠ 0 := by
  refine ⟨fun p => p.1 * p.2, ?_, ?_⟩
  · exact ⟨fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩,
           fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩⟩
  · intro h
    have := congrFun h (1, 1)
    norm_num at this

/-- Hypothesis-sensitivity counterexample (dropping bilinearity):
`f(x, y) = x + y` on `ℚ × ℚ` is linear on `ℚ × ℚ` and nonzero. -/
theorem counterexample_drop_bilinearity :
    ∃ f : ℚ × ℚ → ℚ, IsLinearMap ℚ f ∧ f ≠ 0 := by
  refine ⟨fun p => p.1 + p.2, ?_, ?_⟩
  · exact ⟨fun p q => by simp; ring, fun c p => by simp [smul_eq_mul]; ring⟩
  · intro h
    have := congrFun h (1, 0)
    norm_num at this

/-- Smoke test: `linear_bilinear_triviality` rejects omitting the linearity hypothesis. -/
example : True := by
  fail_if_success
    have : (fun p : ℚ × ℚ => p.1 * p.2) = 0 :=
      linear_bilinear_triviality
        (⟨fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩,
          fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩⟩)
  trivial

#guard_msgs (drop info) in
#print axioms counterexample_drop_linearity
#guard_msgs (drop info) in
#print axioms counterexample_drop_bilinearity

end QuantBible.LinearAnalysis1.Module9.Chapter1.Checks
