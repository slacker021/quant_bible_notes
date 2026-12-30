-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 3
# Target: Theorem: Change of Variable Formula for Definite Integrals
# Markdown Proof: [[Proof of the Change of Variable Formula for Definite Integrals]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2016, Section 6.2.3,
  Theorem 2 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The compact interval `J` is represented explicitly as `Set.Icc c d` with `c ≤ d`,
  and `φ ∈ C¹[α, β]` is represented atomically via `φ'` with `HasDerivWithinAt` and
  `ContinuousOn φ' (Set.Icc α β)`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3

open MeasureTheory Set intervalIntegral

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Change of Variable Formula for definite integrals of a continuous
function `f` composed with a continuously differentiable transformation `φ` on a
non-degenerate compact interval `[α, β]`, without requiring monotonicity of `φ`.
-/
theorem change_of_variable_formula
    (α β c d : ℝ)
    (φ φ' f : ℝ → ℝ)
    (h_order : α < β)
    (h_phi_deriv : ∀ t ∈ Set.Icc α β, HasDerivWithinAt φ (φ' t) (Set.Icc α β) t)
    (h_phi'_cont : ContinuousOn φ' (Set.Icc α β))
    (h_img : ∀ t ∈ Set.Icc α β, φ t ∈ Set.Icc c d)
    (h_f_cont : ContinuousOn f (Set.Icc c d)) :
    ∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * φ' t := by
  -- Milestone 1: Establish continuity of φ on [α, β] and continuity of f on φ([α, β]).
  have h_phi_cont : ContinuousOn φ (Set.uIcc α β) := by
    rw [Set.uIcc_of_le (le_of_lt h_order)]
    exact fun t ht => (h_phi_deriv t ht).continuousWithinAt
  have h_f_cont_img : ContinuousOn f (φ '' Set.uIcc α β) := by
    refine h_f_cont.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le (le_of_lt h_order)] at ht
    exact h_img t ht
  -- Milestone 2: Restrict the derivative hypothesis to the right-hand derivative on (α, β).
  have h_deriv_right :
      ∀ t ∈ Set.Ioo (min α β) (max α β), HasDerivWithinAt φ (φ' t) (Set.Ioi t) t := by
    intro t ht
    rw [min_eq_left (le_of_lt h_order), max_eq_right (le_of_lt h_order)] at ht
    have h_mem : t ∈ Set.Icc α β := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have h_sub : Set.Icc α β ∈ nhdsWithin t (Set.Ioi t) :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    exact (h_phi_deriv t h_mem).mono_of_mem_nhdsWithin h_sub
  -- Milestone 3: Apply the Change of Variable Formula (`integral_comp_mul_deriv''`).
  have h_cov := integral_comp_mul_deriv'' h_phi_cont h_deriv_right
    (by rwa [Set.uIcc_of_le (le_of_lt h_order)])
    h_f_cont_img
  exact h_cov.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `change_of_variable_formula` are jointly satisfiable
by a non-monotone continuously differentiable mapping `φ(t) = t²` on `[-1, 1]` and
a non-constant continuous integrand `f(x) = x + 1` on `[0, 1]`.
-/
lemma change_of_variable_formula_witness :
    ∃ (α β c d : ℝ) (φ φ' f : ℝ → ℝ),
      α < β ∧
      (∀ t ∈ Set.Icc α β, HasDerivWithinAt φ (φ' t) (Set.Icc α β) t) ∧
      ContinuousOn φ' (Set.Icc α β) ∧
      (∀ t ∈ Set.Icc α β, φ t ∈ Set.Icc c d) ∧
      ContinuousOn f (Set.Icc c d) ∧
      (Set.Icc α β).Nonempty ∧
      (∃ t₁ ∈ Set.Icc α β, ∃ t₂ ∈ Set.Icc α β, φ t₁ ≠ φ t₂) ∧
      (∃ x₁ ∈ Set.Icc c d, ∃ x₂ ∈ Set.Icc c d, f x₁ ≠ f x₂) := by
  refine ⟨-1, 1, 0, 1, fun t => t ^ 2, fun t => 2 * t, fun x => x + 1,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have h := (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Set.Icc (-1) 1)
    simpa using h
  · exact (continuous_const.mul continuous_id).continuousOn
  · intro t ht
    refine ⟨sq_nonneg t, ?_⟩
    nlinarith [ht.1, ht.2]
  · exact (continuous_id.add continuous_const).continuousOn
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.change_of_variable_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms change_of_variable_formula

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.change_of_variable_formula_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms change_of_variable_formula_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3
