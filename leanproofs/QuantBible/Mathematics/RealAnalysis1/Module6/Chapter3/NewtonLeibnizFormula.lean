import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 3
# Target: Theorem: Newton-Leibniz Formula
# Markdown Proof: [[Proof of the Newton-Leibniz Formula]]
# Primary Source: W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.21 (ISBN 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Riemann integrability hypothesis is expressed via Mathlib's `IntervalIntegrable f volume a b`,
  and the definite integral is expressed via `intervalIntegral.integral`, which coincides with the
  classical Riemann integral for all Riemann-integrable functions.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3

open MeasureTheory

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the telescoping sum identity for consecutive differences along a
finite sequence of partition nodes, mirroring Step 2 of the Markdown derivation.
-/
private lemma telescoping_partition_sum (Φ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (Φ (x (i + 1)) - Φ (x i)) = Φ (x n) - Φ (x 0) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Newton-Leibniz formula (Fundamental Theorem of Calculus, Part 2):
if `f` is integrable on `[a, b]` with `a < b` and `Φ` is a primitive of `f` that is
continuous on `[a, b]` and differentiable on `(a, b)` with `Φ'(x) = f(x)`, then
`∫ x in a..b, f x = Φ b - Φ a`.
-/
theorem newton_leibniz_formula
    (a b : ℝ)
    (f Φ : ℝ → ℝ)
    (h_order : a < b)
    (h_int : IntervalIntegrable f volume a b)
    (h_cont : ContinuousOn Φ (Set.Icc a b))
    (h_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt Φ (f x) x) :
    ∫ x in a..b, f x = Φ b - Φ a := by
  -- Milestone 1: Weaken strict endpoint ordering to the non-strict form required by FTC-2.
  have h_le : a ≤ b := le_of_lt h_order
  -- Milestone 2: Evaluate the integral via the Fundamental Theorem of Calculus (Part 2).
  calc
    ∫ x in a..b, f x = Φ b - Φ a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h_le h_cont h_deriv h_int

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `newton_leibniz_formula` are jointly satisfiable
by the non-constant function `f(x) = 2x` with primitive `Φ(x) = x^2` on the
non-empty interval `[0, 1]`.
-/
lemma newton_leibniz_formula_witness :
    ∃ (a b : ℝ) (f Φ : ℝ → ℝ),
      a < b ∧
      IntervalIntegrable f volume a b ∧
      ContinuousOn Φ (Set.Icc a b) ∧
      (∀ x ∈ Set.Ioo a b, HasDerivAt Φ (f x) x) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨0, 1, fun x => 2 * x, fun x => x ^ 2, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul continuous_id).intervalIntegrable 0 1
  · exact (continuous_pow 2).continuousOn
  · intro x _
    simpa using hasDerivAt_pow 2 x
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.newton_leibniz_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newton_leibniz_formula

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.newton_leibniz_formula_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newton_leibniz_formula_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3
