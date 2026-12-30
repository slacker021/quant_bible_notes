import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.SingularValueDecompositionForLinearMaps

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.SingularValueDecompositionForLinearMaps
# Markdown Proof: [[Proof of Singular Value Decomposition for Linear Maps.md]]
# Purpose: Kernel-checked sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

-- Audit 1: Kernel-Checked Sensitivity Counterexample
/--
Demonstrates that for a nonzero linear map on `EuclideanSpace ℝ (Fin 2)`,
a degenerate zero singular value assignment `s = fun _ => 0` cannot represent
the map even when the families `e` and `f` are orthonormal.
-/
lemma svd_zero_singular_value_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Fin 1 → ℝ)
      (e f : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      Orthonormal ℝ e ∧
      Orthonormal ℝ f ∧
      ¬ (∀ v, T v = ∑ k : Fin 1, s k • (inner ℝ (e k) v • f k)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, EuclideanSpace.single]
  have he0_ne : e0 ≠ 0 := by
    intro h
    have : ‖e0‖ = 0 := by simp [h]
    linarith
  have hortho : Orthonormal ℝ (fun _ : Fin 1 => e0) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [he0_norm]
  refine ⟨LinearMap.id, fun _ => 0, fun _ => e0, fun _ => e0, ?_, hortho, hortho, ?_⟩
  · intro h
    have : (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) e0 = 0 := by
      simp [h]
    exact he0_ne this
  · intro h
    have := h e0
    simp at this
    exact he0_ne this

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (∃ (m : ℕ) (s : Fin m → ℝ) (e : Fin m → V) (f : Fin m → W),
      m ≤ Module.finrank 𝕜 V ∧
      (∀ k : Fin m, 0 < s k) ∧
      Orthonormal 𝕜 e ∧
      Orthonormal 𝕜 f ∧
      ∀ v : V, T v = ∑ k : Fin m, (s k : 𝕜) • (inner 𝕜 (e k) v • f k)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ (m : ℕ) (s : Fin m → ℝ) (e : Fin m → V) (f : Fin m → W),
      m ≤ Module.finrank 𝕜 V ∧
      (∀ k : Fin m, 0 < s k) ∧
      Orthonormal 𝕜 e ∧
      Orthonormal 𝕜 f ∧
      ∀ v : V, T v = ∑ k : Fin m, (s k : 𝕜) • (inner 𝕜 (e k) v • f k)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.svd_zero_singular_value_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms svd_zero_singular_value_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
