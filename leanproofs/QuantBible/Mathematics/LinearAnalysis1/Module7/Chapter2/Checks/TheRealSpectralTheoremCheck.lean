import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.TheRealSpectralTheorem

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.TheRealSpectralTheorem
# Markdown Proof: [[Proof of The Real Spectral Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops self-adjointness and exhibits the 90-degree rotation on `ℝ²`,
-- which is not symmetric and therefore fails the Real Spectral Theorem conditions.
/--
Demonstrates that without self-adjointness, a linear operator on `ℝ²`
(specifically the 90-degree counterclockwise rotation `(x, y) ↦ (-y, x)`)
need not admit an orthonormal eigenbasis.
-/
lemma real_spectral_theorem_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      ¬ T.IsSymmetric ∧
      ¬ (∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
              (EuclideanSpace ℝ (Fin 2)))
            (μ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ),
            ∀ k, T (b k) = μ k • b k) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![-x 1, x 0]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }
  have h_not_symm : ¬ T.IsSymmetric := by
    intro h_symm
    have h_eq := h_symm (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1])
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h_eq
    linarith
  refine ⟨T, h_not_symm, ?_⟩
  intro h_eig
  have h_iff := real_spectral_theorem T
  exact h_not_symm (h_iff.1.mpr (h_iff.2.mpr h_eig))

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V)
    (hT : T.IsSymmetric) : True := by
  have _ := hT
  fail_if_success
    (have _ : ¬ (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.real_spectral_theorem_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_spectral_theorem_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
