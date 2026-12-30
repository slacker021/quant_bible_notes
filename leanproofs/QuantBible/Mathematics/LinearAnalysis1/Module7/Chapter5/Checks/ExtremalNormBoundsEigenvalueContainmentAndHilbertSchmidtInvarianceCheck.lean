import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.ExtremalNormBoundsEigenvalueContainmentAndHilbertSchmidtInvariance

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.ExtremalNormBoundsEigenvalueContainmentAndHilbertSchmidtInvariance
# Markdown Proof:
  [[Proof of Extremal Norm Bounds, Eigenvalue Containment, and Hilbert-Schmidt Invariance]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nonzero eigenvector premise `x ≠ 0` from `eigenvalue_containment`
-- and shows that the zero vector satisfies `T x = μ • x` for any `μ`, including
-- `μ = 0` which violates `s_min ≤ ‖μ‖` when `s_min = 2`.
/--
Demonstrates that removing the nonzero eigenvector premise `x ≠ 0` from
`eigenvalue_containment` permits `μ = 0` to satisfy `T 0 = 0 • 0` while
violating `s_min ≤ ‖μ‖`.
-/
lemma eigenvalue_containment_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (s : Fin 2 → ℝ)
      (μ : ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ k : Fin 2, 0 ≤ s k) ∧
      (∀ k : Fin 2, (2 : ℝ) ≤ s k ∧ s k ≤ 3) ∧
      (∀ k : Fin 2, LinearMap.adjoint T (T (e k)) = ((s k : ℝ) ^ 2) • e k) ∧
      T x = μ • x ∧
      ¬ ((2 : ℝ) ≤ ‖μ‖ ∧ ‖μ‖ ≤ 3) := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let s : Fin 2 → ℝ := fun k => if k = 0 then 3 else 2
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (fun k => s k * v k)
      map_add' := fun u v => by
        ext k
        simp [mul_add]
      map_smul' := fun c v => by
        ext k
        simp [mul_left_comm] }
  have h_sa : ∀ u v, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    change s k * v.ofLp k * u.ofLp k = v.ofLp k * (s k * u.ofLp k)
    ring
  have h_adj : LinearMap.adjoint T = T := by
    refine LinearMap.ext fun u => ?_
    apply ext_inner_left ℝ
    intro v
    rw [LinearMap.adjoint_inner_right, h_sa]
  have h_eig : ∀ k : Fin 2, LinearMap.adjoint T (T (e k)) = ((s k : ℝ) ^ 2) • e k := by
    intro k
    rw [h_adj]
    ext i
    simp only [T, e, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    by_cases h : i = k
    · subst h
      simp [sq]
    · simp [h]
  refine ⟨T, e, s, 0, 0, ?_, ?_, h_eig, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [s]
  · intro k
    fin_cases k <;> norm_num [s]
  · simp
  · norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (s : Fin n → ℝ)
    (s_min s_max : ℝ)
    (h_s_nonneg : ∀ k : Fin n, 0 ≤ s k)
    (h_s_min_nonneg : 0 ≤ s_min)
    (h_s_max_nonneg : 0 ≤ s_max)
    (h_bounds : ∀ k : Fin n, s_min ≤ s k ∧ s k ≤ s_max)
    (h_eig : ∀ k : Fin n, LinearMap.adjoint T (T (e k)) = ((s k : 𝕜) ^ 2) • e k)
    (μ : 𝕜)
    (x : V)
    (h_nonzero : x ≠ 0)
    (h_eigvec : T x = μ • x) : True := by
  let _ := (T, e, s, s_min, s_max, μ, x)
  have _ := h_s_nonneg
  have _ := h_s_min_nonneg
  have _ := h_s_max_nonneg
  have _ := h_bounds
  have _ := h_eig
  have _ := h_nonzero
  have _ := h_eigvec
  fail_if_success
    (have _ : ¬ (s_min ≤ ‖μ‖ ∧ ‖μ‖ ≤ s_max) := by aesop)
  fail_if_success
    (have _ : ¬ (s_min ≤ ‖μ‖ ∧ ‖μ‖ ≤ s_max) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.eigenvalue_containment_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_containment_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
