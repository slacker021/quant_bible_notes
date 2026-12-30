import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Theorem: Linearity of the Riemann Integral
# Markdown Proof: [[Proof of the Linearity of the Riemann Integral]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 6.12
  (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown statement asserts Riemann integrability and linearity over `[a, b]` with `a < b`;
  the Lean formalization uses Mathlib's canonical `IntervalIntegrable` and `intervalIntegral` with
  respect to `MeasureTheory.volume` on `ℝ`.
  Additional Lean-only technical typeclasses: None (canonical `MeasureTheory.volume` on `ℝ`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory Set

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any two interval-integrable real-valued functions `f` and `g`
on a non-degenerate compact interval `[a, b]` (`a < b`) and any real scalars `α`
and `β`, the linear combination `x ↦ α * f x + β * g x` is interval integrable on
`[a, b]` and its integral equals `α * ∫ x in a..b, f x + β * ∫ x in a..b, g x`.
-/
theorem linearity_of_integral
    (f g : ℝ → ℝ)
    (a b α β : ℝ)
    (h_order : a < b)
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => α * f x + β * g x) volume a b ∧
    ∫ x in a..b, (α * f x + β * g x) =
      α * (∫ x in a..b, f x) + β * (∫ x in a..b, g x) := by
  -- Milestone 1: Record non-degeneracy of `[a, b]`.
  have h_len_pos : 0 < b - a := sub_pos.mpr h_order
  have _ : b - a ≠ 0 := ne_of_gt h_len_pos
  -- Milestone 2: Establish interval integrability of the scaled summands.
  have h_af : IntervalIntegrable (fun x => α * f x) volume a b :=
    hf.const_mul α
  have h_bg : IntervalIntegrable (fun x => β * g x) volume a b :=
    hg.const_mul β
  -- Milestone 3: Conclude integrability and linearity of the integral.
  refine ⟨h_af.add h_bg, ?_⟩
  calc
    ∫ x in a..b, (α * f x + β * g x)
        = (∫ x in a..b, α * f x) + (∫ x in a..b, β * g x) :=
          intervalIntegral.integral_add h_af h_bg
    _ = α * (∫ x in a..b, f x) + β * (∫ x in a..b, g x) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `linearity_of_integral` are jointly satisfiable by
non-constant integrable functions on a non-empty compact interval with nonzero scalars.
-/
lemma linearity_of_integral_witness :
    ∃ (f g : ℝ → ℝ) (a b α β : ℝ),
      a < b ∧
      IntervalIntegrable f volume a b ∧
      IntervalIntegrable g volume a b ∧
      (Icc a b).Nonempty ∧
      (∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, f t₁ ≠ f t₂) ∧
      α ≠ 0 ∧
      β ≠ 0 := by
  refine ⟨fun x => x, fun x => x ^ 2, 0, 1, 2, 3, by norm_num, ?_, ?_, ?_, ?_, by norm_num,
    by norm_num⟩
  · exact continuous_id.intervalIntegrable 0 1
  · exact (continuous_pow 2).intervalIntegrable 0 1
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.linearity_of_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_integral

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.linearity_of_integral_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_integral_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
