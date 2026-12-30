-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 3
# Target: Theorem: Integration by Parts for Definite Integrals
# Markdown Proof: [[Proof of Integration by Parts for Definite Integrals]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.22 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
  Note that continuous differentiability on `[a, b]` is expressed atomically via
  `HasDerivAt u (u' x) x` and `HasDerivAt v (v' x) x` for all `x ∈ Set.Icc a b`,
  together with `ContinuousOn u' (Set.Icc a b)` and `ContinuousOn v' (Set.Icc a b)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3

open intervalIntegral

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the integration by parts formula for definite Riemann integrals of
continuously differentiable functions `u` and `v` over a non-degenerate compact
interval `[a, b]`.
-/
theorem integration_by_parts
    (u v u' v' : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_u_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (h_v_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (h_u'_cont : ContinuousOn u' (Set.Icc a b))
    (h_v'_cont : ContinuousOn v' (Set.Icc a b)) :
    ∫ x in a..b, u x * v' x = (u b * v b - u a * v a) - ∫ x in a..b, u' x * v x := by
  have h_le : a ≤ b := h_order.le
  -- Part 1: Continuity and interval integrability of `u * v'` and `u' * v` on `[a, b]`.
  have h_u_cont : ContinuousOn u (Set.Icc a b) := fun x hx =>
    (h_u_deriv x hx).continuousAt.continuousWithinAt
  have h_v_cont : ContinuousOn v (Set.Icc a b) := fun x hx =>
    (h_v_deriv x hx).continuousAt.continuousWithinAt
  have h_uv'_cont : ContinuousOn (fun x => u x * v' x) (Set.Icc a b) :=
    h_u_cont.mul h_v'_cont
  have h_u'v_cont : ContinuousOn (fun x => u' x * v x) (Set.Icc a b) :=
    h_u'_cont.mul h_v_cont
  have h_uv'_int : IntervalIntegrable (fun x => u x * v' x) MeasureTheory.volume a b :=
    h_uv'_cont.intervalIntegrable_of_Icc h_le
  have h_u'v_int : IntervalIntegrable (fun x => u' x * v x) MeasureTheory.volume a b :=
    h_u'v_cont.intervalIntegrable_of_Icc h_le
  -- Part 2: Product rule for `w x := u x * v x` and integrability of `w'`.
  have h_w_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => u t * v t) (u' x * v x + u x * v' x) x :=
    fun x hx => (h_u_deriv x hx).mul (h_v_deriv x hx)
  have h_w'_cont : ContinuousOn (fun x => u' x * v x + u x * v' x) (Set.Icc a b) :=
    h_u'v_cont.add h_uv'_cont
  have h_w'_int : IntervalIntegrable (fun x => u' x * v x + u x * v' x) MeasureTheory.volume a b :=
    h_w'_cont.intervalIntegrable_of_Icc h_le
  -- Part 3: Apply the Newton-Leibniz formula and linearity of the integral.
  have h_ftc :
      ∫ x in a..b, (u' x * v x + u x * v' x) = u b * v b - u a * v a := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by
        intro x hx
        rw [Set.uIcc_of_le h_le] at hx
        exact h_w_deriv x hx)
      h_w'_int
  have h_lin :
      ∫ x in a..b, (u' x * v x + u x * v' x) =
        (∫ x in a..b, u' x * v x) + (∫ x in a..b, u x * v' x) :=
    intervalIntegral.integral_add h_u'v_int h_uv'_int
  have h_sum :
      (∫ x in a..b, u' x * v x) + (∫ x in a..b, u x * v' x) = u b * v b - u a * v a := by
    calc
      (∫ x in a..b, u' x * v x) + (∫ x in a..b, u x * v' x)
          = ∫ x in a..b, (u' x * v x + u x * v' x) := h_lin.symm
      _ = u b * v b - u a * v a := h_ftc
  linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `integration_by_parts` are jointly satisfiable by
non-constant continuously differentiable functions over a non-empty closed interval.
-/
lemma integration_by_parts_witness :
    ∃ (u v u' v' : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      (∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x) ∧
      (∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x) ∧
      ContinuousOn u' (Set.Icc a b) ∧
      ContinuousOn v' (Set.Icc a b) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, u x₁ ≠ u x₂) ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, v x₁ ≠ v x₂) := by
  refine ⟨fun x => x, fun x => x * x, fun _ => 1, fun x => 2 * x, 0, 1,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact hasDerivAt_id x
  · intro x _
    have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
    exact h.congr_deriv (by dsimp [id]; ring)
  · exact continuousOn_const
  · exact (continuous_const.mul continuous_id).continuousOn
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.integration_by_parts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integration_by_parts

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.integration_by_parts_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integration_by_parts_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3
