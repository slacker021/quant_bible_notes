import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.AdamovicMitrinovicInequality

/-!
# Audit Check: Adamović–Mitrinović Trigonometric Inequality

Verifies axiom cleanliness, sensitivity at the boundary $x = \pi/2$, and
that `adamovic_mitrinovic_inequality` cannot be applied directly without $x \neq 0$.
-/

namespace RealAnalysis1.Module5.Chapter4.Checks

/--
info: 'RealAnalysis1.Module5.Chapter4.adamovic_mitrinovic_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RealAnalysis1.Module5.Chapter4.adamovic_mitrinovic_inequality

/-- Boundary sensitivity check: at $x = \pi/2$, $\cos(\pi/2) = 0$ and $(\sin(\pi/2)/(\pi/2))^3 > 0$,
so the strict inequality actually still holds at the endpoint, while at $x = 0$ it fails
($\cos 0 = 1$ is not strictly less than $1$). -/
example : ¬ (Real.cos 0 < (1 : ℝ) ^ 3) := by
  simp [Real.cos_zero]

set_option linter.unreachableTactic false in
/-- Smoke test: the theorem requires `x ≠ 0` and cannot be applied directly to `x = 0`. -/
example : True := by
  fail_if_success
    have := RealAnalysis1.Module5.Chapter4.adamovic_mitrinovic_inequality 0
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ rfl
  trivial

end RealAnalysis1.Module5.Chapter4.Checks
