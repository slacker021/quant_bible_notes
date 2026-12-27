import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.CoordinateExtractionDualBasis

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6 - Duality
# Target: Audit and Counterexample Checks for Coordinate Extraction and Dual-Basis Expansion
# Markdown Proof: [[Proof of Coordinate Extraction and Dual-Basis Expansion]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.111
  (DOI: 10.1007/978-3-031-41026-0)
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open BigOperators

/--
Hypothesis-sensitivity counterexample showing that dropping the Kronecker delta
condition `h_dual` invalidates coordinate extraction on `ℝ²`.
-/
theorem coordinate_extraction_without_dual_false :
    ∃ (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (φ : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
      (v : Fin 2 → ℝ),
      v ≠ ∑ j : Fin 2, φ j v • b j := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let φ : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) := fun _ => 0
  let v : Fin 2 → ℝ := ![1, 0]
  refine ⟨b, φ, v, ?_⟩
  intro h_eq
  have h0 : v 0 = (∑ j : Fin 2, φ j v • b j) 0 := congrFun h_eq 0
  simp [v, φ] at h0

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks.coordinate_extraction_without_dual_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_extraction_without_dual_false

/--
Lightweight smoke test verifying that `linarith` cannot derive a contradiction
from the hypotheses of `coordinate_extraction_expansion`.
-/
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (b : Module.Basis (Fin n) F V)
    (φ : Fin n → (V →ₗ[F] F))
    (h_dual : ∀ j k : Fin n, φ j (b k) = if k = j then (1 : F) else 0)
    (v : V) :
    v = ∑ j : Fin n, φ j v • b j := by
  fail_if_success contradiction
  exact coordinate_extraction_expansion b φ h_dual v

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
