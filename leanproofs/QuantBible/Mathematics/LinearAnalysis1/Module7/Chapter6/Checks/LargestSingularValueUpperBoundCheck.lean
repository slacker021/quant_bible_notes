import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.LargestSingularValueUpperBound

/-!
# Audit File for: Module7.Chapter6.LargestSingularValueUpperBound
# Markdown Proof: [[Proof of Largest Singular Value Upper Bound]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

open scoped BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the upper-bound premise `∀ k, s k ≤ s₁` admits a
concrete linear map on `ℝ²` (`T(x₁, x₂) = (3x₁, 2x₂)`) with `s₁ = 2` for which
the bound `‖T v‖ ≤ s₁ * ‖v‖` fails at `v = e₀`.
-/
lemma largest_singular_value_upper_bound_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Fin 2 → ℝ) (s₁ : ℝ)
      (e : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ k : Fin 2, 0 ≤ s k) ∧
      0 ≤ s₁ ∧
      Orthonormal ℝ e ∧
      Orthonormal ℝ f ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        T v = ∑ k : Fin 2, ((s k : ℝ) * inner ℝ (e k) v) • f k) ∧
      ¬ (∀ v : EuclideanSpace ℝ (Fin 2), ‖T v‖ ≤ s₁ * ‖v‖) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let s : Fin 2 → ℝ := ![3, 2]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => ∑ k : Fin 2, (s k * inner ℝ (b k) v) • b k
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [inner_smul_right, smul_smul]
        ring_nf }
  refine ⟨T, s, 2, b, b, ?_, by norm_num, b.orthonormal, b.orthonormal, fun _ => rfl, ?_⟩
  · intro k; fin_cases k <;> norm_num [s]
  · intro h_bound
    have h0 := h_bound (b 0)
    have h_eval : T (b 0) = (3 : ℝ) • b 0 := by
      simp [T, Fin.sum_univ_two, s, b.orthonormal.1]
    rw [h_eval] at h0
    simp [norm_smul, b.orthonormal.1] at h0
    norm_num at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V W : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (m : ℕ)
    (s : Fin m → ℝ)
    (s₁ : ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (h_s_nonneg : ∀ k : Fin m, 0 ≤ s k)
    (h_s₁_ge : ∀ k : Fin m, s k ≤ s₁)
    (h_s₁_nonneg : 0 ≤ s₁)
    (h_e : Orthonormal 𝕜 e)
    (h_f : Orthonormal 𝕜 f)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝕜) * inner 𝕜 (e k) v) • f k) : True := by
  have _ := h_s_nonneg
  have _ := h_s₁_ge
  have _ := h_s₁_nonneg
  have _ := h_e
  have _ := h_f
  have _ := h_svd
  fail_if_success
    (have _ : ¬ (∀ v : V, ‖T v‖ ≤ s₁ * ‖v‖) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ v : V, ‖T v‖ ≤ s₁ * ‖v‖) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.largest_singular_value_upper_bound_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms largest_singular_value_upper_bound_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
