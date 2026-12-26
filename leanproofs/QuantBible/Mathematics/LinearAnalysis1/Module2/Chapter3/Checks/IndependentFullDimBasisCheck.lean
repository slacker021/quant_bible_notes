import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.IndependentFullDimBasis

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.IndependentFullDimBasis
# Markdown Proof: [[Proof that a Linearly Independent List of Full Dimension is a Basis]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the linear independence premise `h_indep` and exhibits a concrete list
-- of length `Module.finrank ℝ (Fin 2 → ℝ) = 2` in `ℝ²` that cannot form a basis.
/--
Demonstrates that removing linear independence admits a list of length
`Module.finrank ℝ (Fin 2 → ℝ) = 2` in `ℝ²` (namely the repeated vector `(1, 0), (1, 0)`)
that fails to form a basis.
-/
lemma independent_full_dim_is_basis_sensitivity_counterexample :
    ∃ (v : Fin 2 → (Fin 2 → ℝ)),
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      ¬ LinearIndependent ℝ v ∧
      ¬ (∃ B : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ), ∀ i, B i = v i) := by
  let v : Fin 2 → (Fin 2 → ℝ) := ![![1, 0], ![1, 0]]
  have h_finrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  have h_not_indep : ¬ LinearIndependent ℝ v := by
    intro h_indep
    have h_eq : v 0 = v 1 := rfl
    have : (0 : Fin 2) = 1 := h_indep.injective h_eq
    exact Fin.zero_ne_one this
  have h_not_basis : ¬ (∃ B : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ), ∀ i, B i = v i) := by
    rintro ⟨B, hB⟩
    apply h_not_indep
    have h_eq : v = ⇑B := funext fun i => (hB i).symm
    rw [h_eq]
    exact B.linearIndependent
  exact ⟨v, h_finrank, h_not_indep, h_not_basis⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (v : Fin (Module.finrank F V) → V)
    (h_indep : LinearIndependent F v) : True := by
  have _ := h_indep
  fail_if_success
    (have _ : ¬ (∃ B : Module.Basis (Fin (Module.finrank F V)) F V, ∀ i, B i = v i) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ B : Module.Basis (Fin (Module.finrank F V)) F V, ∀ i, B i = v i) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks.independent_full_dim_is_basis_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms independent_full_dim_is_basis_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks
