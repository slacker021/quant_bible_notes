import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.FiniteDimCriterionNullRange

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Checks for Finite-Dimensionality Criterion from Null Space and Range
# Markdown Proof: [[Proof of Finite-Dimensionality Criterion from Null Space and Range]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

/--
Hypothesis-sensitivity counterexample: dropping finite-dimensionality of the range breaks the
criterion. The identity map on `ℕ → ℝ` has a trivial (hence finite-dimensional) null space,
yet its domain is not finite-dimensional.
-/
lemma finite_ker_alone_does_not_imply_finite_domain :
    ∃ (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)),
      Module.Finite ℝ (LinearMap.ker T) ∧
      ¬ Module.Finite ℝ (ℕ → ℝ) := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := LinearMap.id
  have h_ker_bot : LinearMap.ker T = ⊥ := LinearMap.ker_id
  have h_ker_fd : Module.Finite ℝ (LinearMap.ker T) := by
    rw [h_ker_bot]
    infer_instance
  have h_not_fd : ¬ Module.Finite ℝ (ℕ → ℝ) := by
    intro h_fd
    have h_indep : LinearIndependent ℝ (fun n : ℕ => Pi.single n (1 : ℝ) : ℕ → (ℕ → ℝ)) :=
      Pi.linearIndependent_single_one ℕ ℝ
    exact Module.Finite.not_linearIndependent_of_infinite
      (fun n : ℕ => Pi.single n (1 : ℝ) : ℕ → (ℕ → ℝ)) h_indep
  exact ⟨T, h_ker_fd, h_not_fd⟩

/--
Poison-pill smoke test: confirms that standard automated tactics cannot derive the negation
of `finite_dim_criterion_null_range` from its ambient hypotheses.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W)
    (h_ker_fd : Module.Finite 𝔽 (LinearMap.ker T))
    (h_range_fd : Module.Finite 𝔽 (LinearMap.range T)) :
    Module.Finite 𝔽 V := by
  fail_if_success exact absurd (finite_dim_criterion_null_range T h_ker_fd h_range_fd)
  exact finite_dim_criterion_null_range T h_ker_fd h_range_fd

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.finite_ker_alone_does_not_imply_finite_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_ker_alone_does_not_imply_finite_domain

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
