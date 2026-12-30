import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.EckartYoungMirskyBestLowRankApproximation

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.EckartYoungMirskyBestLowRankApproximation
# Markdown Proof: [[Proof of Eckart-Young-Mirsky Best Low-Rank Approximation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the antitone (non-increasing) ordering premise `h_s_anti` on the singular values.
-- With `s = ![1, 5]` and `k = 1`, `truncatedSVD` retains the smaller singular value `1`,
-- giving error `‖T - T_1‖ = 5`, while keeping the larger singular value yields error `1 < 5`.
/--
Demonstrates that removing the non-increasing ordering premise `h_s_anti` admits a concrete
`2`-dimensional diagonal operator whose truncated operator `truncatedSVD` fails to minimize
the operator-norm approximation error among rank-at-most-`1` maps.
-/
lemma eckart_young_mirsky_sensitivity_counterexample :
    ∃ (s : Fin 2 → ℝ)
      (e : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (T S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin 2, 0 < s j) ∧
      ¬ Antitone s ∧
      Orthonormal ℝ e ∧
      (∀ v, T v = ∑ j : Fin 2, s j • inner ℝ (e j) v • e j) ∧
      Module.finrank ℝ (LinearMap.range S) ≤ 1 ∧
      ‖(T - S).toContinuousLinearMap‖ < ‖(T - truncatedSVD (𝕜 := ℝ) s e e 1).toContinuousLinearMap‖ := by
  let s : Fin 2 → ℝ := ![1, 5]
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    truncatedSVD (𝕜 := ℝ) s e e 2
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (5 : ℝ) • (innerSL ℝ (e 1)).toLinearMap.smulRight (e 1)
  have h_on : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have h_filt2 : Finset.univ.filter (fun j : Fin 2 => j.val < 2) = Finset.univ := by
    ext j
    fin_cases j <;> simp
  have h_filt1 : Finset.univ.filter (fun j : Fin 2 => j.val < 1) = {0} := by
    ext j
    fin_cases j <;> simp
  refine ⟨s, e, T, S, ?_, ?_, h_on, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [s]
  · intro h_anti
    have h_le := h_anti (by decide : (0 : Fin 2) ≤ 1)
    norm_num [s] at h_le
  · intro v
    change truncatedSVD (𝕜 := ℝ) s e e 2 v = _
    rw [truncatedSVD_apply, h_filt2]
    simp [Fin.sum_univ_two]
  · have h_sub : LinearMap.range S ≤ Submodule.span ℝ {e 1} := by
      rintro _ ⟨v, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have h_ne : e 1 ≠ 0 := by
      intro h0
      have := h_on.1 1
      rw [h0, norm_zero] at this
      norm_num at this
    calc
      Module.finrank ℝ (LinearMap.range S)
          ≤ Module.finrank ℝ (Submodule.span ℝ ({e 1} : Set (EuclideanSpace ℝ (Fin 2)))) :=
            Submodule.finrank_mono h_sub
      _ = 1 := finrank_span_singleton h_ne
      _ ≤ 1 := le_rfl
  · have h_TS_le : ‖(T - S).toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      change ‖(T - S) v‖ ≤ 1 * ‖v‖
      have h_eq : (T - S) v = (inner ℝ (e 0) v) • e 0 := by
        rw [LinearMap.sub_apply]
        change truncatedSVD (𝕜 := ℝ) s e e 2 v - S v = _
        rw [truncatedSVD_apply, h_filt2]
        simp [S, Fin.sum_univ_two, s]
      rw [h_eq, one_mul, norm_smul, h_on.1 0, mul_one]
      have h_cs := norm_inner_le_norm (𝕜 := ℝ) (e 0) v
      simpa [h_on.1 0] using h_cs
    have h_TT1_ge : (5 : ℝ) ≤ ‖(T - truncatedSVD (𝕜 := ℝ) s e e 1).toContinuousLinearMap‖ := by
      have h_val : (T - truncatedSVD (𝕜 := ℝ) s e e 1) (e 1) = (5 : ℝ) • e 1 := by
        rw [LinearMap.sub_apply]
        change truncatedSVD (𝕜 := ℝ) s e e 2 (e 1) - truncatedSVD (𝕜 := ℝ) s e e 1 (e 1) = _
        rw [truncatedSVD_apply, truncatedSVD_apply, h_filt2, h_filt1]
        simp [Fin.sum_univ_two, s, h_on.1 1, h_on.2 (by decide : (0 : Fin 2) ≠ 1)]
      have h_bound :=
        ContinuousLinearMap.le_opNorm (T - truncatedSVD (𝕜 := ℝ) s e e 1).toContinuousLinearMap (e 1)
      change ‖(T - truncatedSVD (𝕜 := ℝ) s e e 1) (e 1)‖ ≤
        ‖(T - truncatedSVD (𝕜 := ℝ) s e e 1).toContinuousLinearMap‖ * ‖e 1‖ at h_bound
      rw [h_val, norm_smul, Real.norm_of_nonneg (by norm_num), h_on.1 1, mul_one, mul_one] at h_bound
      exact h_bound
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (m k : ℕ)
    (h_k_pos : 1 ≤ k)
    (h_k_lt : k < m)
    (s : Fin m → ℝ)
    (h_s_pos : ∀ j : Fin m, 0 < s j)
    (h_s_anti : Antitone s)
    (e : Fin m → V)
    (h_e : Orthonormal 𝕜 e)
    (f : Fin m → W)
    (h_f : Orthonormal 𝕜 f)
    (T : V →ₗ[𝕜] W)
    (h_svd : ∀ v : V, T v = ∑ j : Fin m, (s j : 𝕜) • inner 𝕜 (e j) v • f j) : True := by
  have _ := h_k_pos
  have _ := h_k_lt
  have _ := h_s_pos
  have _ := h_s_anti
  have _ := h_e
  have _ := h_f
  have _ := h_svd
  fail_if_success
    (have _ : ¬ (‖(T - truncatedSVD (𝕜 := 𝕜) s e f k).toContinuousLinearMap‖ = s ⟨k, h_k_lt⟩) := by
      aesop)
  fail_if_success
    (have _ : ¬ (‖(T - truncatedSVD (𝕜 := 𝕜) s e f k).toContinuousLinearMap‖ = s ⟨k, h_k_lt⟩) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.eckart_young_mirsky_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eckart_young_mirsky_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
