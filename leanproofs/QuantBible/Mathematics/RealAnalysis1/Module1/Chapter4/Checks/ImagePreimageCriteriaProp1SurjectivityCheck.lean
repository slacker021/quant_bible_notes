import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCriteriaProp1Surjectivity
import Mathlib.Tactic.Linarith

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCriteriaProp1Surjectivity
# Markdown Proof: [[Proof of Image-Preimage Criteria for Surjectivity and Bijectivity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping surjectivity admits a concrete mapping `Unit → Bool`
for which `∀ B', f '' (f ⁻¹' B') = B'` fails.
-/
lemma surjectivity_criterion_sensitivity_counterexample :
    ∃ (f : Unit → Bool),
      ¬ Function.Surjective f ∧
      ¬ (∀ B' : Set Bool, f '' (f ⁻¹' B') = B') := by
  let f : Unit → Bool := fun _ => false
  have h_not_surj : ¬ Function.Surjective f := by
    intro h_surj
    obtain ⟨_, hfx⟩ := h_surj true
    exact Bool.false_ne_true hfx
  refine ⟨f, h_not_surj, ?_⟩
  intro h_all
  exact h_not_surj ((surjectivity_image_preimage_criterion f).mpr h_all)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (h_surj : Function.Surjective f) : True := by
  have _ := h_surj
  fail_if_success
    (have _ : ¬ (∀ B' : Set Y, f '' (f ⁻¹' B') = B') := by aesop)
  fail_if_success
    (have _ : ¬ (∀ B' : Set Y, f '' (f ⁻¹' B') = B') := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.surjectivity_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjectivity_criterion_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
