import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceLeftRightInversesEquidim
import Mathlib.Tactic.Linarith

/-!
# Audit File: EquivalenceLeftRightInversesEquidim
# Markdown Proof: [[Proof of Equivalence of Left and Right Inverses on Equidimensional Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the equidimensional hypothesis `finrank F V = finrank F W` allows
linear maps `S : (ℝ × ℝ) →ₗ[ℝ] ℝ` given by `S(x₁, x₂) = x₁` and `T : ℝ →ₗ[ℝ] (ℝ × ℝ)`
given by `T(x) = (x, 0)` satisfying `S.comp T = LinearMap.id` while `T.comp S ≠ LinearMap.id`.
-/
lemma equivalence_left_right_inverses_equidim_sensitivity_counterexample :
    ∃ (S : (ℝ × ℝ) →ₗ[ℝ] ℝ) (T : ℝ →ₗ[ℝ] (ℝ × ℝ)),
      S.comp T = LinearMap.id ∧
      T.comp S ≠ LinearMap.id := by
  let S : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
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
  refine ⟨S, T, ?_, ?_⟩
  · ext
    rfl
  · intro h_ts
    have h_pair : (T.comp S) (0, 1) = (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (0, 1) :=
      congr_arg (fun f => f (0, 1)) h_ts
    have h_snd : (0 : ℝ) = 1 := congr_arg Prod.snd h_pair
    norm_num at h_snd

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (h_dim : Module.finrank F V = Module.finrank F W)
    (S : V →ₗ[F] W)
    (T : W →ₗ[F] V) : True := by
  have _ := h_dim
  have _ := S
  have _ := T
  fail_if_success
    (have _ : ¬ (S.comp T = LinearMap.id ↔ T.comp S = LinearMap.id) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.equivalence_left_right_inverses_equidim_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_left_right_inverses_equidim_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
