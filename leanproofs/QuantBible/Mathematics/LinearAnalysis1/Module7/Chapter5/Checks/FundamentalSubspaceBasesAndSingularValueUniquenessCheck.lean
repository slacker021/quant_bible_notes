import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.FundamentalSubspaceBasesAndSingularValueUniqueness

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.
    FundamentalSubspaceBasesAndSingularValueUniqueness
# Markdown Proof:
  [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing strict positivity `∀ k, 0 < s k` admits a concrete SVD-form
expansion with `s_0 = 0` for the zero operator where `range T ≠ span (range f)`.
-/
lemma fundamental_subspace_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (s : Fin 1 → ℝ)
      (e f : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      Antitone s ∧
      Orthonormal ℝ e ∧
      Orthonormal ℝ f ∧
      (∀ v, T v = ∑ k : Fin 1, ((s k : ℝ) * inner ℝ (e k) v) • f k) ∧
      LinearMap.range T ≠ Submodule.span ℝ (Set.range f) := by
  let b : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.basisFun (Fin 1) ℝ
  refine ⟨0, fun _ => 0, fun k => b k, fun k => b k, ?_, b.orthonormal, b.orthonormal, ?_, ?_⟩
  · intro _ _ _
    exact le_rfl
  · intro v
    simp
  · intro h_eq
    have h_mem : b 0 ∈ Submodule.span ℝ (Set.range (fun k : Fin 1 => b k)) :=
      Submodule.subset_span ⟨0, rfl⟩
    rw [← h_eq, LinearMap.range_zero] at h_mem
    have h_zero : b 0 = 0 := (Submodule.mem_bot ℝ).mp h_mem
    have h_norm := b.orthonormal.1 0
    rw [h_zero, norm_zero] at h_norm
    norm_num at h_norm

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    {m : ℕ}
    (T : V →ₗ[𝔽] W)
    (s : Fin m → ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (h_pos : ∀ k : Fin m, 0 < s k)
    (h_anti : Antitone s)
    (he : Orthonormal 𝔽 e)
    (hf : Orthonormal 𝔽 f)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k) : True := by
  have _ := h_pos
  have _ := h_anti
  have _ := he
  have _ := hf
  have _ := h_svd
  fail_if_success
    (have _ : LinearMap.range T ≠ Submodule.span 𝔽 (Set.range f) := by aesop)
  fail_if_success
    (have _ : LinearMap.range T ≠ Submodule.span 𝔽 (Set.range f) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.fundamental_subspace_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fundamental_subspace_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
