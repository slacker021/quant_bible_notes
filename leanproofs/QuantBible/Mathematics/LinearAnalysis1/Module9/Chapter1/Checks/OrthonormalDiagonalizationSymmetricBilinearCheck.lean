/-
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Audit Target: `orthonormal_diagonalization_symmetric_bilinear`
# Primary Module:
#   QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.OrthonormalDiagonalizationSymmetricBilinear
-/

import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.OrthonormalDiagonalizationSymmetricBilinear

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks

open Matrix

/--
Demonstrates that symmetry is necessary for diagonalization in an orthonormal basis:
the alternating bilinear form `ρ(x, y) = x₀ y₁ - x₁ y₀` on `ℝ²` has `ρ(u, u) = 0` for
every vector `u`, so any matrix representation has zero diagonal and cannot be diagonal
while remaining nonzero.
-/
theorem symmetric_hypothesis_counterexample :
    ∃ (ρ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2))),
      ρ ≠ 0 ∧
      ¬ ∃ e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
          ∀ i j : Fin 2, i ≠ j → LinearMap.BilinForm.toMatrix e.toBasis ρ i j = 0 := by
  let ρ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.mk₂ ℝ (fun x y => x 0 * y 1 - x 1 * y 0)
      (by intro x₁ x₂ y; simp; ring)
      (by intro c x y; simp; ring)
      (by intro x y₁ y₂; simp; ring)
      (by intro c x y; simp; ring)
  refine ⟨ρ, ?_, ?_⟩
  · intro h0
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hval : ρ u v = 0 := by rw [h0]; rfl
    change u 0 * v 1 - u 1 * v 0 = 0 at hval
    simp [u, v] at hval
  · rintro ⟨e, he⟩
    have hmat_zero : LinearMap.BilinForm.toMatrix e.toBasis ρ = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [LinearMap.BilinForm.toMatrix_apply]
        change (e i) 0 * (e i) 1 - (e i) 1 * (e i) 0 = 0
        ring
      · exact he i j hij
    have hρ_zero : ρ = 0 := by
      have := congrArg (Matrix.toBilin e.toBasis) hmat_zero
      simpa using this
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hval : ρ u v = 0 := by rw [hρ_zero]; rfl
    change u 0 * v 1 - u 1 * v 0 = 0 at hval
    simp [u, v] at hval

/--
Smoke test verifying that automated solvers cannot derive the negation of
`orthonormal_diagonalization_symmetric_bilinear` from its premises.
-/
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (_hn_dim : Module.finrank ℝ V = n) (_hn_pos : 1 ≤ n)
    (ρ : LinearMap.BilinForm ℝ V)
    (_h_sym : ∀ u v : V, ρ u v = ρ v u) :
    True := by
  fail_if_success
    (have _ : ¬ ∃ e : OrthonormalBasis (Fin n) ℝ V,
      ∀ i j : Fin n, i ≠ j → LinearMap.BilinForm.toMatrix e.toBasis ρ i j = 0 := by tauto)
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks.symmetric_hypothesis_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symmetric_hypothesis_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks
