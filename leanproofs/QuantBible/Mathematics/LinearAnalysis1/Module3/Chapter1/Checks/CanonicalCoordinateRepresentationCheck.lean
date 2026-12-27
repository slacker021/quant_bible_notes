import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.CanonicalCoordinateRepresentation

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.CanonicalCoordinateRepresentation
# Markdown Proof:
  [[Proof of Canonical Coordinate Representation of Linear Maps between Coordinate Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the linearity assumption and exhibits a concrete function `f : ℝ² → ℝ²`
-- that cannot be represented by any matrix `A : Fin 2 → Fin 2 → ℝ`.
/--
Demonstrates that removing linearity admits a concrete map `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)`
with positive dimensions for which no matrix representation exists.
-/
lemma canonical_coordinate_representation_sensitivity_counterexample :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      0 < (2 : ℕ) ∧
      ¬ ∃ A : Fin 2 → Fin 2 → ℝ,
          ∀ (x : Fin 2 → ℝ) (j : Fin 2), f x j = ∑ k : Fin 2, A j k * x k := by
  refine ⟨fun _ j => if j = 0 then 1 else 0, by norm_num, ?_⟩
  rintro ⟨A, h_A⟩
  have h_zero : (1 : ℝ) = ∑ k : Fin 2, A 0 k * (0 : ℝ) := h_A 0 0
  simp at h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {m n : ℕ}
    (h_m : 0 < m)
    (h_n : 0 < n)
    (T : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) : True := by
  have _ := h_m
  have _ := h_n
  have _ := T
  fail_if_success
    (have _ :
      ¬ ∃! A : Fin m → Fin n → 𝔽,
          ∀ (x : Fin n → 𝔽) (j : Fin m), T x j = ∑ k : Fin n, A j k * x k := by aesop)
  fail_if_success
    (have _ :
      ¬ ∃! A : Fin m → Fin n → 𝔽,
          ∀ (x : Fin n → 𝔽) (j : Fin m), T x j = ∑ k : Fin n, A j k * x k := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks.canonical_coordinate_representation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_coordinate_representation_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks
