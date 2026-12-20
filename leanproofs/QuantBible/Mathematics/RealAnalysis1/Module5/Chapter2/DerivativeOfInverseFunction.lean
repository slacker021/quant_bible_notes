-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.ContinuousOn

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - The Algebra of Derivatives
# Target: Theorem: The Derivative of an Inverse Function
# Markdown Proof: [[Proof of The Derivative of an Inverse Function]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Chapter 5 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `f g : ℝ → ℝ` represent a function and its local right inverse around `y₀ : ℝ`,
  `f' : ℝ` is the derivative of `f` at `g y₀`,
  `hg_cont : ContinuousAt g y₀` ensures continuity of the inverse at `y₀`,
  `hf_deriv : HasDerivAt f f' (g y₀)` gives differentiability of `f` at `g y₀`,
  `hf'_ne : f' ≠ 0` ensures the derivative is nonzero, and
  `h_inv : ∀ᶠ y in nhds y₀, f (g y) = y` expresses that `g` is a local right inverse of `f`
  near `y₀`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves the derivative of an inverse function: if `g` is continuous at `y₀`, `f` has nonzero
derivative `f'` at `g y₀`, and `f (g y) = y` in a neighborhood of `y₀`, then `g` is
differentiable at `y₀` with derivative `f'⁻¹`.
-/
theorem derivative_of_inverse_function
    (f g : ℝ → ℝ)
    (f' y₀ : ℝ)
    (hg_cont : ContinuousAt g y₀)
    (hf_deriv : HasDerivAt f f' (g y₀))
    (hf'_ne : f' ≠ 0)
    (h_inv : ∀ᶠ y in nhds y₀, f (g y) = y) :
    HasDerivAt g f'⁻¹ y₀ :=
  HasDerivAt.of_local_left_inverse hg_cont hf_deriv hf'_ne h_inv

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `derivative_of_inverse_function` are jointly
satisfiable by the concrete nonlinear pair `f x = x ^ 2` and `g y = √y` at `y₀ = 4`
(where `g 4 = 2` and `f' = 4 ≠ 0`).
-/
lemma derivative_of_inverse_function_witness :
    ∃ (f g : ℝ → ℝ) (f' y₀ : ℝ),
      ContinuousAt g y₀ ∧
      HasDerivAt f f' (g y₀) ∧
      f' ≠ 0 ∧
      (∀ᶠ y in nhds y₀, f (g y) = y) := by
  refine ⟨fun x => x ^ 2, Real.sqrt, 4, 4, ?_, ?_, by norm_num, ?_⟩
  · exact Real.continuous_sqrt.continuousAt
  · have h_sqrt : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h_sqrt]
    convert hasDerivAt_pow 2 (2 : ℝ) using 1
    norm_num
  · filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 4)] with y hy
    exact Real.sq_sqrt (le_of_lt hy)

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.derivative_of_inverse_function' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derivative_of_inverse_function

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.derivative_of_inverse_function_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derivative_of_inverse_function_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
