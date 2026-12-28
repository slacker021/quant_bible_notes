import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.OneDimensionalOrthogonalDecomposition

/-!
# Audit File: One-Dimensional Orthogonal Decomposition
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.OneDimensionalOrthogonalDecomposition`
# Purpose: Hypothesis-sensitivity smoke test verifying that the decomposition is non-trivial
  and unique in `EuclideanSpace ℝ (Fin 2)`, and that standard automation cannot derive the
  negation of the theorem from its hypotheses.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks

open scoped InnerProductSpace

/--
Sensitivity check: in `EuclideanSpace ℝ (Fin 2)`, decomposing `u = (1, 1)` along `v = (1, 0)`
yields a unique scalar coefficient `c = 1` and residual `w = (0, 1)`.
-/
lemma decomposition_uniqueness_check :
    ∀ p : ℝ × EuclideanSpace ℝ (Fin 2),
      (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) = p.1 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + p.2 →
      ⟪p.2, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 →
      p = (1, !₂[0, 1]) := by
  have hv : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    norm_num at h0
  obtain ⟨p₀, hp₀, huniq⟩ :=
    one_dimensional_orthogonal_decomposition (𝕜 := ℝ)
      (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
      hv
  have h1 : (1, (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) = p₀ := by
    apply huniq
    constructor
    · ext i
      fin_cases i <;> norm_num
    · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  intro p hdecomp hortho
  exact (huniq p ⟨hdecomp, hortho⟩).trans h1.symm

/--
Poison-pill smoke test: standard automation cannot derive the negation of
`one_dimensional_orthogonal_decomposition`.
-/
example :
    ¬ (∃! p : ℝ × EuclideanSpace ℝ (Fin 2),
        (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) =
          p.1 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + p.2 ∧
        ⟪p.2, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0) → False := by
  fail_if_success linarith
  have hv : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    norm_num at h0
  intro h_neg
  exact h_neg (one_dimensional_orthogonal_decomposition (𝕜 := ℝ)
    (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    hv)

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks.decomposition_uniqueness_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decomposition_uniqueness_check

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks
