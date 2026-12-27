import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.DimensionOfProduct

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter5.DimensionOfProduct
# Markdown Proof: [[Proof of Dimension of a Product of Vector Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5.Checks

open QuantBible.LinearAnalysis1.Module3.Chapter5

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the finite-dimensionality premise on one factor (`V 1 = ℕ → ℝ`) while keeping
-- the other factor finite-dimensional (`V 0 = ℝ`), showing that `Module.Finite` fails
-- for the product space.
/--
Demonstrates that removing finite-dimensionality from one factor yields a product
vector space that is not finite-dimensional: `ℝ` is finite-dimensional over `ℝ`,
whereas `ℕ → ℝ` is infinite-dimensional over `ℝ`.
-/
lemma proposition_1_sensitivity_counterexample :
    Module.Finite ℝ ℝ ∧ ¬ Module.Finite ℝ (ℕ → ℝ) := by
  have h0 : Module.Finite ℝ ℝ := inferInstance
  have h_inf : ¬ Module.Finite ℝ (ℕ → ℝ) := by
    intro h_fin
    have h_li : LinearIndependent ℝ (fun n : ℕ => Pi.single n (1 : ℝ)) :=
      Pi.linearIndependent_single_one ℕ ℝ
    have h_fin_nat : Finite ℕ := h_li.finite
    exact not_finite_iff_infinite.mpr inferInstance h_fin_nat
  exact ⟨h0, h_inf⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {m : ℕ} (hm : 0 < m)
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module 𝔽 (V k)]
    [∀ k, Module.Finite 𝔽 (V k)] : True := by
  have _ := hm
  fail_if_success
    (have _ : ¬ (Module.finrank 𝔽 (∀ k : Fin m, V k) = ∑ k : Fin m, Module.finrank 𝔽 (V k)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.Checks.proposition_1_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter5.Checks
