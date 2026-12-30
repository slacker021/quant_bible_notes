import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.SingularValueDecompositionOfAdjointAndPseudoinverse

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.SingularValueDecompositionOfAdjointAndPseudoinverse
# Markdown Proof: [[Proof of Singular Value Decomposition of the Adjoint and the Pseudoinverse.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the strict positivity premise `h_pos` on singular values and exhibits a concrete
-- model where `s 0 = 0`, so the pseudoinverse inverse-scaling formula fails to be defined
-- with strictly positive singular values.
/--
Demonstrates that removing the strict positivity premise on the singular value list
admits a degenerate zero singular value on `EuclideanSpace ℝ (Fin 2)` for which `h_pos` fails.
-/
lemma svd_of_adjoint_and_pseudoinverse_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Fin 1 → ℝ)
      (e f : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      Antitone s ∧
      Orthonormal ℝ e ∧
      Orthonormal ℝ f ∧
      (∀ v, T v = ∑ k : Fin 1, ((s k : ℝ) * inner ℝ (e k) v) • f k) ∧
      ¬ (∀ k : Fin 1, 0 < s k) := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have he : Orthonormal ℝ (fun _ : Fin 1 => u) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [hu_norm]
  refine ⟨0, fun _ => 0, fun _ => u, fun _ => u, fun _ _ _ => le_rfl, he, he, ?_, ?_⟩
  · intro v; simp
  · push Not; exact ⟨0, le_rfl⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    {m : ℕ}
    (T : V →ₗ[𝔽] W)
    (T_pinv : W →ₗ[𝔽] V)
    (T_adj_pinv : V →ₗ[𝔽] W)
    (s : Fin m → ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (h_pos : ∀ k : Fin m, 0 < s k)
    (h_anti : Antitone s)
    (he : Orthonormal 𝔽 e)
    (hf : Orthonormal 𝔽 f)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k)
    (h_pinv_orth : ∀ w : W, T_pinv w ∈ (LinearMap.ker T)ᗮ)
    (h_pinv_proj : ∀ w : W, T (T_pinv w) = ((LinearMap.range T).orthogonalProjectionOnto w : W))
    (h_adj_pinv_orth : ∀ v : V, T_adj_pinv v ∈ (LinearMap.ker T.adjoint)ᗮ)
    (h_adj_pinv_proj : ∀ v : V,
      T.adjoint (T_adj_pinv v) = ((LinearMap.range T.adjoint).orthogonalProjectionOnto v : V)) :
    True := by
  have _ := h_pos
  have _ := h_anti
  have _ := he
  have _ := hf
  have _ := h_svd
  have _ := h_pinv_orth
  have _ := h_pinv_proj
  have _ := h_adj_pinv_orth
  have _ := h_adj_pinv_proj
  fail_if_success
    (have _ : T_adj_pinv ≠ T_pinv.adjoint := by aesop)
  fail_if_success
    (have _ : T_adj_pinv ≠ T_pinv.adjoint := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.svd_of_adjoint_and_pseudoinverse_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms svd_of_adjoint_and_pseudoinverse_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
