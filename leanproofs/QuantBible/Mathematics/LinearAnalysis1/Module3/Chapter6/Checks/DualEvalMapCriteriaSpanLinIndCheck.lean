import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualEvalMapCriteriaSpanLinInd

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualEvalMapCriteriaSpanLinInd
# Markdown Proof: [[Proof of Dual Evaluation-Map Criteria for Spanning and Linear Independence]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that without the spanning hypothesis on a list of vectors in `ℝ^2`,
the dual evaluation map `dualEvalMapV` fails to be injective.
-/
lemma prop1a_sensitivity_counterexample :
    ∃ (v : Fin 1 → (Fin 2 → ℝ)),
      Submodule.span ℝ (Set.range v) ≠ ⊤ ∧
      ¬ Function.Injective (dualEvalMapV (𝔽 := ℝ) v) := by
  let v : Fin 1 → (Fin 2 → ℝ) := fun _ => Pi.single 0 1
  have h_not_inj : ¬ Function.Injective (dualEvalMapV (𝔽 := ℝ) v) := by
    intro h_inj
    have h_eq : dualEvalMapV v (LinearMap.proj 1) = dualEvalMapV v 0 := by
      funext k
      simp [dualEvalMapV_apply, v, Pi.single_apply]
    have h_proj_zero : (LinearMap.proj (R := ℝ) (1 : Fin 2) : Module.Dual ℝ (Fin 2 → ℝ)) = 0 :=
      h_inj h_eq
    have h_one_zero : (1 : ℝ) = 0 := by
      have := congr_arg (fun f : Module.Dual ℝ (Fin 2 → ℝ) => f (Pi.single 1 1)) h_proj_zero
      simpa [Pi.single_apply] using this
    norm_num at h_one_zero
  refine ⟨v, ?_, h_not_inj⟩
  intro h_span
  exact h_not_inj ((prop1a_span_iff_injective v).mp h_span)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {m : ℕ} (v : Fin m → V) (φ : Fin m → Module.Dual 𝔽 V) : True := by
  have _ := (v, φ)
  fail_if_success
    (have _ : ¬ (Submodule.span 𝔽 (Set.range v) = ⊤ ↔
        Function.Injective (dualEvalMapV (𝔽 := 𝔽) v)) := by
      aesop)
  fail_if_success
    (have _ : ¬ (Submodule.span 𝔽 (Set.range φ) = ⊤ ↔
        Function.Injective (dualEvalMapDual φ)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks.prop1a_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop1a_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
