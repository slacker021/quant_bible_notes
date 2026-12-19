import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCriteriaProp2Bijectivity
import Mathlib.Tactic.Linarith

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCriteriaProp2Bijectivity
# Markdown Proof: [[Proof of Image-Preimage Criteria for Surjectivity and Bijectivity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that surjectivity alone (without injectivity) admits a concrete
mapping `Bool → Unit` that satisfies `∀ B', f '' (f ⁻¹' B') = B'` while failing
the bijectivity criterion `∀ A, f ⁻¹' (f '' A) = A`.
-/
lemma bijectivity_criterion_sensitivity_counterexample :
    ∃ (f : Bool → Unit),
      (∀ B' : Set Unit, f '' (f ⁻¹' B') = B') ∧
      ¬ (∀ A : Set Bool, f ⁻¹' (f '' A) = A) := by
  let f : Bool → Unit := fun _ => ()
  have h_surj : Function.Surjective f := fun _ => ⟨false, rfl⟩
  refine ⟨f, (surjectivity_image_preimage_criterion f).mp h_surj, ?_⟩
  intro h_pre_img
  have h_bij : Function.Bijective f :=
    (bijectivity_image_preimage_criterion f).mpr
      ⟨h_pre_img, (surjectivity_image_preimage_criterion f).mp h_surj⟩
  exact Bool.false_ne_true (h_bij.1 rfl)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (h_bij : Function.Bijective f) : True := by
  have _ := h_bij
  fail_if_success
    (have _ : ¬ ((∀ A : Set X, f ⁻¹' (f '' A) = A) ∧
      (∀ B' : Set Y, f '' (f ⁻¹' B') = B')) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ A : Set X, f ⁻¹' (f '' A) = A) ∧
      (∀ B' : Set Y, f '' (f ⁻¹' B') = B')) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.bijectivity_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijectivity_criterion_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
