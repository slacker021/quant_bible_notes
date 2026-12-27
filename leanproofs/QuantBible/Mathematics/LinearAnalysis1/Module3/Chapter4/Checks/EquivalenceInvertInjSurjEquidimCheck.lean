import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceInvertInjSurjEquidim
import Mathlib.Tactic.Linarith

/-!
# Audit File: EquivalenceInvertInjSurjEquidim
# Markdown Proof: [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the equidimensionality hypothesis `finrank V = finrank W` allows an
injective linear map `T : ℝ →ₗ[ℝ] (ℝ × ℝ)` given by `T(x) = (x, 0)` that fails to be surjective.
-/
lemma equivalence_invert_inj_surj_equidim_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] (ℝ × ℝ)),
      Function.Injective T ∧
      ¬ Function.Surjective T := by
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
  · intro h_surj
    rcases h_surj (0, 1) with ⟨x, hx⟩
    have h_snd : (0 : ℝ) = 1 := congr_arg Prod.snd hx
    norm_num at h_snd

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (h_dim : Module.finrank F V = Module.finrank F W)
    (T : V →ₗ[F] W) : True := by
  have _ := h_dim
  have _ := T
  fail_if_success
    (have _ :
      ¬ (Function.Injective T ↔ Function.Surjective T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.equivalence_invert_inj_surj_equidim_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_invert_inj_surj_equidim_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
