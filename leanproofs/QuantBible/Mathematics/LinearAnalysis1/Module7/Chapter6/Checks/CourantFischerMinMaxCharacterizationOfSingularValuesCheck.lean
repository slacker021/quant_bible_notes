import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.CourantFischerMinMaxCharacterizationOfSingularValues

/-!
# Audit File for: CourantFischerMinMaxCharacterizationOfSingularValues
# Markdown Proof: [[Proof of Courant-Fischer Min-Max Characterization of Singular Values]]
# Purpose: Hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `Antitone s` premise and shows that a non-antitone ordering `s = (0, 3)`
-- violates the conclusion `IsLeast ... (s ⟨2 - 1, _⟩)` = `3` (since the actual minimum
-- over 1-dimensional subspaces of `ℝ²` for `T(x₀, x₁) = (0, 3 x₁)` is `0 < 3`).
/--
Demonstrates that removing the decreasing ordering hypothesis `Antitone s` admits a
concrete linear operator on `ℝ²` with `k = 1` where `s ⟨n - k, _⟩` is not a lower bound
for the restricted operator norms over 1-dimensional subspaces.
-/
lemma courant_fischer_antitone_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Fin 2 → ℝ)
      (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      1 ≤ 2 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      (∀ j, 0 ≤ s j) ∧
      ¬ Antitone s ∧
      (∀ j, (LinearMap.adjoint T ∘ₗ T) (e j) = ((s j : ℝ) ^ 2) • e j) ∧
      ¬ IsLeast
          {r : ℝ | ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ U = 1 ∧
            r = ‖(T.domRestrict U).toContinuousLinearMap‖}
          (s ⟨2 - 1, by omega⟩) := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let s : Fin 2 → ℝ := ![0, 3]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then 3 * x i else 0)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  have h_self_adj : ∀ x y : EuclideanSpace ℝ (Fin 2),
      inner ℝ (T x) y = inner ℝ x (T y) := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T,
      LinearMap.coe_mk, AddHom.coe_mk, star_trivial, Fin.isValue,
      ↓reduceIte, zero_ne_one, zero_mul, mul_zero, zero_add]
    ring
  have h_adj_eq : LinearMap.adjoint T = T := by
    refine LinearMap.ext fun x => ?_
    refine ext_inner_right ℝ ?_
    intro y
    rw [LinearMap.adjoint_inner_left, h_self_adj]
  refine ⟨T, s, e, by norm_num, by simp [finrank_euclideanSpace], ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [s]
  · intro h_anti
    have h := h_anti (show (0 : Fin 2) ≤ 1 by decide)
    norm_num [s] at h
  · intro j
    rw [LinearMap.comp_apply, h_adj_eq]
    fin_cases j <;> ext i <;> fin_cases i <;> simp [T, e, s, EuclideanSpace.basisFun_apply]
    norm_num
  · intro h_least
    let U₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e 0}
    have hU₀_dim : Module.finrank ℝ U₀ = 1 := by
      have h_ne : e 0 ≠ 0 := by
        intro h0
        have := congrArg norm h0
        simp [e.orthonormal.1 0] at this
      exact finrank_span_singleton h_ne
    have h_zero_norm : ‖(T.domRestrict U₀).toContinuousLinearMap‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine ContinuousLinearMap.opNorm_le_bound _ le_rfl ?_
      intro x
      rw [zero_mul]
      have hx : ∃ c : ℝ, c • e 0 = x.val := Submodule.mem_span_singleton.mp x.property
      rcases hx with ⟨c, hc⟩
      have hTx : T x.val = 0 := by
        rw [← hc, map_smul]
        ext i
        fin_cases i <;> simp [T, e, EuclideanSpace.basisFun_apply]
      change ‖T x.val‖ ≤ 0
      rw [hTx, norm_zero]
    have h_le := h_least.2 ⟨U₀, hU₀_dim, h_zero_norm.symm⟩
    norm_num [s] at h_le

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n : ℕ}
    (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕜 V = n)
    (T : V →ₗ[𝕜] W)
    (s : Fin n → ℝ)
    (hs_nonneg : ∀ j, 0 ≤ s j)
    (hs_anti : Antitone s)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (he : ∀ j, (LinearMap.adjoint T ∘ₗ T) (e j) = ((s j : 𝕜) ^ 2) • e j)
    (k : ℕ)
    (hk1 : 1 ≤ k)
    (hk2 : k ≤ n) : True := by
  have _ := hn; have _ := hdim; have _ := hs_nonneg; have _ := hs_anti
  have _ := he; have _ := hk1; have _ := hk2
  let _ := (T, s, e, k)
  fail_if_success
    (have _ : ¬ IsLeast
        {r : ℝ | ∃ U : Submodule 𝕜 V, Module.finrank 𝕜 U = k ∧
          r = ‖(T.domRestrict U).toContinuousLinearMap‖}
        (s ⟨n - k, by omega⟩) := by aesop)
  fail_if_success
    (have _ : ¬ IsLeast
        {r : ℝ | ∃ U : Submodule 𝕜 V, Module.finrank 𝕜 U = k ∧
          r = ‖(T.domRestrict U).toContinuousLinearMap‖}
        (s ⟨n - k, by omega⟩) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.courant_fischer_antitone_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms courant_fischer_antitone_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
