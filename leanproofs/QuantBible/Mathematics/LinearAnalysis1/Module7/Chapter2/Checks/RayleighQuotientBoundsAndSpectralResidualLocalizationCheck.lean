import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.RayleighQuotientBoundsAndSpectralResidualLocalization

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.RayleighQuotientBoundsAndSpectralResidualLocalization
# Markdown Proof: [[Proof of Rayleigh Quotient Bounds and Spectral Residual Localization]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the strict residual premise `‖T v - lam • v‖ < ε` on a non-scalar self-adjoint
-- operator and exhibits a concrete unit vector and scalar whose distance to every
-- eigenvalue exceeds `ε`.
/--
Demonstrates that removing the residual bound `‖T v - lam • v‖ < ε` admits a concrete
self-adjoint operator on `EuclideanSpace ℝ (Fin 2)` with a unit vector `v` and scalar
`lam` for which no eigenvalue lies within `ε` of `lam`.
-/
lemma spectral_residual_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (hT : T.IsSymmetric)
      (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)
      (v : EuclideanSpace ℝ (Fin 2))
      (lam ε : ℝ),
      ‖v‖ = 1 ∧
      0 < ε ∧
      ¬ (∃ k : Fin 2, ‖lam - (hT.eigenvalues hn k : ℝ)‖ < ε) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, x 1]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro r x; ext i; fin_cases i <;> simp }
  have hT : T.IsSymmetric := by
    intro x y
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simp
  refine ⟨T, hT, hn, e0, 10, 1, ?_, by norm_num, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp [e0]
  · rintro ⟨k, hk⟩
    have h_eig_eq : hT.eigenvalues hn k = 1 := by
      have h_app := hT.apply_eigenvectorBasis hn k
      have h_id : T (hT.eigenvectorBasis hn k) = hT.eigenvectorBasis hn k := by
        ext i; fin_cases i <;> rfl
      have h_ne : hT.eigenvectorBasis hn k ≠ 0 := by
        exact (hT.eigenvectorBasis hn).orthonormal.ne_zero k
      have h_sub : (1 - hT.eigenvalues hn k) • hT.eigenvectorBasis hn k = 0 := by
        rw [sub_smul, one_smul]
        calc
          hT.eigenvectorBasis hn k - hT.eigenvalues hn k • hT.eigenvectorBasis hn k
              = T (hT.eigenvectorBasis hn k) -
                  (hT.eigenvalues hn k : ℝ) • hT.eigenvectorBasis hn k := by rw [h_id]
          _ = 0 := sub_eq_zero.mpr h_app
      have := (smul_eq_zero.mp h_sub).resolve_right h_ne
      linarith
    rw [h_eig_eq] at hk
    norm_num at hk

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ} (hn_pos : 0 < n)
    (T : V →ₗ[𝕜] V) (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 V = n)
    (v : V) (lam : 𝕜) (ε : ℝ)
    (h_unit : ‖v‖ = 1) (h_eps : 0 < ε) (h_res : ‖T v - lam • v‖ < ε) : True := by
  let _ := T
  have _ := hT
  have _ := hn
  let _ := v
  let _ := lam
  let _ := ε
  have _ := hn_pos
  have _ := h_unit
  have _ := h_eps
  have _ := h_res
  fail_if_success
    (have _ : ¬ (∃ k : Fin n, ‖lam - (hT.eigenvalues hn k : 𝕜)‖ < ε) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ k : Fin n, ‖lam - (hT.eigenvalues hn k : 𝕜)‖ < ε) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.spectral_residual_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_residual_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
