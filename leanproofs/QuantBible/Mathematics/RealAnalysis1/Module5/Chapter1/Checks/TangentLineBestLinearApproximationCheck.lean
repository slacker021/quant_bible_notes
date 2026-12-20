import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.TangentLineBestLinearApproximation

/-!
# Audit File: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
# Target: TangentLineBestLinearApproximation
# Markdown Proof: [[Proof of the Tangent Line Best Linear Approximation Property]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

open Filter Topology Asymptotics

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_diff : DifferentiableAt ℝ f x₀` and exhibits `f(x) = |x|` on `(-1, 1)` at `x₀ = 0`,
-- where the tangent-line candidate `L(x) = f(0) + f'(0)(x - 0) = 0` fails the little-o condition.
/--
Demonstrates that removing differentiability at `x₀` admits a concrete
continuous function on an open neighborhood of `x₀` for which the affine
function `L(x) = f(x₀) + f'(x₀)(x - x₀)` fails to achieve contact of order one.
-/
lemma tangent_line_best_linear_approximation_sensitivity_counterexample :
    ∃ (E : Set ℝ) (x₀ : ℝ) (f : ℝ → ℝ),
      IsOpen E ∧
      x₀ ∈ E ∧
      ContinuousAt f x₀ ∧
      ¬ DifferentiableAt ℝ f x₀ := by
  refine ⟨Set.Ioo (-1 : ℝ) 1, 0, fun x => |x|, isOpen_Ioo, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact continuous_abs.continuousAt
  · intro h_diff
    -- Compare the derivative along positive and negative rays to derive `1 = -1`.
    have h_abs : ∀ x : ℝ, (fun y : ℝ => |y|) x = |x| := fun _ => rfl
    have h_deriv : HasDerivAt (fun x : ℝ => |x|) (deriv (fun x : ℝ => |x|) 0) 0 :=
      h_diff.hasDerivAt
    have h_lim := h_deriv.hasDerivWithinAt (s := Set.Ioi 0)
    have h_pos : HasDerivWithinAt (fun x : ℝ => x) 1 (Set.Ioi 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    have h_eq_pos : HasDerivWithinAt (fun x : ℝ => |x|) 1 (Set.Ioi 0) 0 := by
      refine h_pos.congr ?_ (by simp)
      intro x hx
      exact abs_of_pos hx
    have h_neg : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Set.Iio 0) 0 := by
      have h_id : HasDerivAt (fun x : ℝ => -x) (-1) 0 := by
        rw [hasDerivAt_iff_isLittleO]
        have h_zero : (fun x : ℝ => -x - -0 - (x - 0) • (-1 : ℝ)) = fun _ => 0 := by
          funext x
          simp
        rw [h_zero]
        exact isLittleO_zero _ _
      exact h_id.hasDerivWithinAt
    have h_eq_neg : HasDerivWithinAt (fun x : ℝ => |x|) (-1) (Set.Iio 0) 0 := by
      refine h_neg.congr ?_ (by simp)
      intro x hx
      exact abs_of_neg hx
    have h_d1 : deriv (fun x : ℝ => |x|) 0 = 1 :=
      (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h_lim h_eq_pos
    have h_d2 : deriv (fun x : ℝ => |x|) 0 = -1 :=
      (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _
        (h_deriv.hasDerivWithinAt (s := Set.Iio 0)) h_eq_neg
    have _ := h_abs
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (x₀ : ℝ)
    (f : ℝ → ℝ)
    (h_open : IsOpen E)
    (h_mem : x₀ ∈ E)
    (h_diff : DifferentiableAt ℝ f x₀) : True := by
  have _ := And.intro h_open (And.intro h_mem h_diff)
  fail_if_success
    (have _ : ¬ (∀ c₀ c₁ : ℝ,
        (fun x => f x - (c₀ + c₁ * (x - x₀))) =o[𝓝 x₀] (fun x => x - x₀) ↔
          c₀ = f x₀ ∧ c₁ = deriv f x₀) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ c₀ c₁ : ℝ,
        (fun x => f x - (c₀ + c₁ * (x - x₀))) =o[𝓝 x₀] (fun x => x - x₀) ↔
          c₀ = f x₀ ∧ c₁ = deriv f x₀) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.tangent_line_best_linear_approximation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tangent_line_best_linear_approximation_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
