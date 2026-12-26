import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.SubspaceFiniteDimensional

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.SubspaceFiniteDimensional
# Markdown Proof:
  [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Dropping the finite-dimensionality premise `Module.Finite F V` allows the top subspace
-- `U = ⊤` of an infinite-dimensional space `V = ℕ →₀ ℝ` to fail to be finite-dimensional.
/--
Demonstrates that removing the finite-dimensionality assumption on the ambient space `V` admits
a subspace (namely `⊤ : Submodule ℝ (ℕ →₀ ℝ)`) that is not finite-dimensional.
-/
lemma subspace_finite_dimensional_sensitivity_counterexample :
    ∃ (U : Submodule ℝ (ℕ →₀ ℝ)),
      ¬ Module.Finite ℝ (ℕ →₀ ℝ) ∧
      ¬ Module.Finite ℝ U := by
  refine ⟨⊤, ?_, ?_⟩
  · intro h_fin
    have h_fin_nat : Finite ℕ := by
      have := h_fin
      exact Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℝ))
    exact not_finite ℕ
  · intro h_fin_top
    have : Module.Finite ℝ (⊤ : Submodule ℝ (ℕ →₀ ℝ)) := h_fin_top
    have h_equiv : (⊤ : Submodule ℝ (ℕ →₀ ℝ)) ≃ₗ[ℝ] (ℕ →₀ ℝ) := Submodule.topEquiv
    have h_fin : Module.Finite ℝ (ℕ →₀ ℝ) := Module.Finite.equiv h_equiv
    have h_fin_nat : Finite ℕ := by
      have := h_fin
      exact Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℝ))
    exact not_finite ℕ

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V)
    (h_fin : Module.Finite F V) : True := by
  have _ := U
  have _ := h_fin
  fail_if_success
    (have _ : ¬ Module.Finite F U := by aesop)
  fail_if_success
    (have _ : ¬ Module.Finite F U := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks.subspace_finite_dimensional_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_finite_dimensional_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks
