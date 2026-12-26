import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.MonotonicitySubspaceDim

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.MonotonicitySubspaceDim
# Markdown Proof: [[Proof of Monotonicity of Subspace Dimension]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `FiniteDimensional` hypothesis on `V`. In Mathlib, `Module.finrank` returns `0`
-- for infinite-dimensional vector spaces, so a 1-dimensional subspace of `ℕ →₀ ℝ` violates
-- `Module.finrank ℝ U ≤ Module.finrank ℝ V`.
/--
Demonstrates that removing `[FiniteDimensional F V]` permits a subspace `U` of an
infinite-dimensional vector space `V = ℕ →₀ ℝ` whose `Module.finrank` exceeds `Module.finrank ℝ V`.
-/
lemma monotonicity_of_subspace_dimension_sensitivity_counterexample :
    ∃ (U : Submodule ℝ (ℕ →₀ ℝ)),
      ¬ (Module.finrank ℝ U ≤ Module.finrank ℝ (ℕ →₀ ℝ)) := by
  let e0 : ℕ →₀ ℝ := Finsupp.single 0 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 : e0 0 = 0 := congr_arg (fun f => f 0) h
    simp [e0] at h0
  let U : Submodule ℝ (ℕ →₀ ℝ) := Submodule.span ℝ {e0}
  have h_li : LinearIndependent ℝ (fun _ : Unit => e0) :=
    linearIndependent_unique_iff.mpr he0_ne
  have h_dim_U : Module.finrank ℝ U = 1 := by
    have h_eq : U = Submodule.span ℝ (Set.range (fun _ : Unit => e0)) := by
      simp [U]
    rw [h_eq]
    simpa using Module.finrank_eq_card_basis (Module.Basis.span h_li)
  have h_dim_V : Module.finrank ℝ (ℕ →₀ ℝ) = 0 := by
    have h_rank : Module.rank ℝ (ℕ →₀ ℝ) = Cardinal.aleph0 := by simp
    unfold Module.finrank
    rw [h_rank]
    simp
  refine ⟨U, ?_⟩
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (F : Type*)
    (V : Type*)
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (U : Submodule F V) : True := by
  have _ := U
  fail_if_success
    (have _ : ¬ (Module.finrank F U ≤ Module.finrank F V) := by aesop)
  fail_if_success
    (have _ : ¬ (Module.finrank F U ≤ Module.finrank F V) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks.monotonicity_of_subspace_dimension_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_of_subspace_dimension_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks
