import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.OrthogonalityPreservingLinearMapsAsScaledIsometries

/-!
# Audit File for: OrthogonalityPreservingLinearMapsAsScaledIsometries
# Markdown Proof: [[Proof of Orthogonality-Preserving Linear Maps as Scaled Isometries]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the orthogonality-preservation premise (`h_orth`) and exhibits a nonzero
-- diagonal scaling map `(x₀, x₁) ↦ (2x₀, x₁)` on `ℝ²` that is not a scalar
-- multiple of any linear isometry.
/--
Demonstrates that removing the orthogonality-preservation premise admits a
nonzero linear map on `ℝ²` that cannot be expressed as a positive scalar
multiple of any linear isometry.
-/
lemma orthogonality_preserving_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      ¬ ∃ (c : ℝ) (S : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
          0 < c ∧ ∀ v, T v = c • S v := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then 2 * x 0 else x 1)
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by
        intro r x; ext i; fin_cases i <;> simp [mul_left_comm] }
  refine ⟨T, ?_, ?_⟩
  · intro h_zero
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h0 : T e0 0 = 0 := by simp [h_zero]
    have h2 : T e0 0 = 2 := by simp [T, e0]
    linarith
  · rintro ⟨c, S, hc_pos, h_eq⟩
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have h_norm0 : ‖T e0‖ = c := by
      rw [h_eq e0, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos), S.norm_map]
      simp [e0]
    have h_norm1 : ‖T e1‖ = c := by
      rw [h_eq e1, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos), S.norm_map]
      simp [e1]
    have h_Te0 : ‖T e0‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [T, e0]
    have h_Te1 : ‖T e1‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [T, e1, Fin.sum_univ_two]
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (h_orth : ∀ u v : V, ⟪u, v⟫_𝕜 = 0 → ⟪T u, T v⟫_𝕜 = 0)
    (h_ne : T ≠ 0) : True := by
  have _ := h_orth
  have _ := h_ne
  fail_if_success
    (have _ : ¬ ∃ (c : ℝ) (S : V →ₗᵢ[𝕜] W), 0 < c ∧ ∀ v : V, T v = (c : 𝕜) • S v := by aesop)
  fail_if_success
    (have _ : ¬ ∃ (c : ℝ) (S : V →ₗᵢ[𝕜] W), 0 < c ∧ ∀ v : V, T v = (c : 𝕜) • S v := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.orthogonality_preserving_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonality_preserving_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
