import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.SpanningFullDimBasis

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.SpanningFullDimBasis
# Markdown Proof: [[Proof that a Spanning List of Full Dimension is a Basis]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the spanning hypothesis admits a family of length
`dim ℝ² = 2` in `ℝ²` that is neither linearly independent nor spanning.
-/
lemma spanning_full_dim_is_basis_sensitivity_counterexample :
    ∃ (v : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → (Fin 2 → ℝ)),
      ¬ (LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = ⊤) := by
  refine ⟨fun _ => 0, ?_⟩
  intro h
  have h_li : LinearIndependent ℝ (fun _ : Fin (Module.finrank ℝ (Fin 2 → ℝ)) => (0 : Fin 2 → ℝ)) :=
    h.1
  have h_dim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  let i0 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) := ⟨0, by omega⟩
  have h_ne : (0 : Fin 2 → ℝ) ≠ 0 := h_li.ne_zero i0
  exact h_ne rfl

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (v : Fin (Module.finrank F V) → V)
    (h_span : Submodule.span F (Set.range v) = ⊤) : True := by
  have _ := h_span
  fail_if_success
    (have _ : ¬ (LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks.spanning_full_dim_is_basis_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spanning_full_dim_is_basis_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks
