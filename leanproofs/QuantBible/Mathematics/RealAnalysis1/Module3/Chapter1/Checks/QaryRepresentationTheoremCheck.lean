import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.QaryRepresentationTheorem

/-!
# Audit & Sensitivity Checks: Theorem: Periodicity of Rational q-ary Expansions
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Sensitivity Check 1: Base q = 1 is invalid (fails the `2 ≤ q` premise).
example : ¬ (2 ≤ 1) := by decide

-- Sensitivity Check 2: A constant tail of `q - 1` digits (e.g. `0.999...` in base 10)
-- is rejected by `IsCanonicalQaryExpansion`.
example : ¬ IsCanonicalQaryExpansion 10 (1 : ℝ) 0 (fun _ => 9) := by
  rintro ⟨_, hno_tail, _⟩
  exact hno_tail ⟨0, fun _ _ => rfl⟩

-- Smoke Test: `qary_representation_theorem` requires `2 ≤ q`.
example : True := by
  fail_if_success
    have _ := qary_representation_theorem 1 (by decide) (1 / 3 : ℝ)
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.qary_representation_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qary_representation_theorem

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
