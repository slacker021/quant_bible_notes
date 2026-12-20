import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.DarbouxObstruction

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.DarbouxObstruction
# Markdown Proof: [[Proof of Darboux Obstruction and Intermediate Value Theorem for Derivatives]]
# Purpose: Kernel-checked sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.DarbouxObstructionCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.DarbouxObstruction

-- Audit 1: Kernel-Checked Sensitivity Counterexample
/-- The Heaviside step function admits no primitive on the open interval `(-1, 1)`. -/
theorem heaviside_lacks_primitive_on_Ioo :
    ¬ ∃ F : ℝ → ℝ, IsPrimitive F heaviside (Set.Ioo (-1 : ℝ) 1) :=
  heaviside_no_primitive (a := -1 / 2) (b := 1 / 2)
    Set.ordConnected_Ioo
    ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
    (by norm_num)
    (by norm_num)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {I J : Set ℝ} {F f : ℝ → ℝ}
    (hJ_sub : J ⊆ I)
    (hJ_ord : J.OrdConnected)
    (hprim : IsPrimitive F f I) : True := by
  have _ := hJ_sub
  have _ := hJ_ord
  have _ := hprim
  fail_if_success
    (have _ : ¬ IsPreconnected (f '' J) := by aesop)
  fail_if_success
    (have _ : ¬ IsPreconnected (f '' J) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.DarbouxObstructionCheck.heaviside_lacks_primitive_on_Ioo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heaviside_lacks_primitive_on_Ioo

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.DarbouxObstructionCheck
