import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceInvertibilityBijectivity
import Mathlib.Tactic.Linarith

/-!
# Audit File: EquivalenceInvertibilityBijectivity
# Markdown Proof: [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping surjectivity allows an injective linear map `T : ℝ →ₗ[ℝ] (ℝ × ℝ)`
given by `T(x) = (x, 0)` that fails to be invertible.
-/
lemma equivalence_invertibility_bijectivity_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] (ℝ × ℝ)),
      Function.Injective T ∧
      ¬ (∃ S : (ℝ × ℝ) →ₗ[ℝ] ℝ, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) := by
  let T : ℝ →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (x, 0)
      map_add' := fun x y => by
        ext
        · rfl
        · simp
      map_smul' := fun c x => by
        ext
        · rfl
        · simp }
  refine ⟨T, ?_, ?_⟩
  · intro x y h_eq
    exact congr_arg Prod.fst h_eq
  · rintro ⟨S, _, h_ts⟩
    have h_pair : (T.comp S) (0, 1) = (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (0, 1) :=
      congr_arg (fun f => f (0, 1)) h_ts
    have h_snd : (0 : ℝ) = 1 := congr_arg Prod.snd h_pair
    norm_num at h_snd

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) : True := by
  have _ := T
  fail_if_success
    (have _ :
      ¬ ((∃ S : W →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ↔
          Function.Injective T ∧ Function.Surjective T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.equivalence_invertibility_bijectivity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_invertibility_bijectivity_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
