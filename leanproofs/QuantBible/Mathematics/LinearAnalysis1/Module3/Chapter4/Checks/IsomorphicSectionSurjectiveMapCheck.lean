import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.IsomorphicSectionSurjectiveMap
import Mathlib.Tactic.Linarith

/-!
# Audit File: IsomorphicSectionSurjectiveMap
# Markdown Proof: [[Proof of Isomorphic Section of a Surjective Linear Map]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping surjectivity allows the inclusion `T : ℝ →ₗ[ℝ] (ℝ × ℝ)`, `T(x) = (x, 0)`,
for which no subspace `U` of `ℝ` makes `T.domRestrict U` invertible onto `ℝ × ℝ`.
-/
lemma isomorphic_section_surjective_map_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] (ℝ × ℝ)),
      ¬ (∃ U : Submodule ℝ ℝ,
        ∃ S : (ℝ × ℝ) →ₗ[ℝ] U,
          S.comp (T.domRestrict U) = LinearMap.id ∧
          (T.domRestrict U).comp S = LinearMap.id) := by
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
  refine ⟨T, ?_⟩
  rintro ⟨U, S, _, h_ts⟩
  have h_pair :
      ((T.domRestrict U).comp S) (0, 1) =
        (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (0, 1) :=
    congr_arg (fun f => f (0, 1)) h_ts
  have h_snd : (0 : ℝ) = 1 := congr_arg Prod.snd h_pair
  norm_num at h_snd

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W)
    (h_surj : Function.Surjective T) : True := by
  have _ := h_surj
  fail_if_success
    (have _ :
      ¬ (∃ U : Submodule F V,
        ∃ S : W →ₗ[F] U,
          S.comp (T.domRestrict U) = LinearMap.id ∧
          (T.domRestrict U).comp S = LinearMap.id) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.isomorphic_section_surjective_map_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isomorphic_section_surjective_map_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
