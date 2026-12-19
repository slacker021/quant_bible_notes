-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.BolzanoCauchyZeroTheorem
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Darboux Intermediate-Value Theorem
# Markdown Proof: [[Proof of the Darboux Intermediate-Value Theorem]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.23
  (ISBN: 978-0070542358); Abbott, *Understanding Analysis*, 2nd ed., 2015, Theorem 4.5.1
  (ISBN: 978-1493927111)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  An interval `I ⊆ ℝ` is represented via `Set.OrdConnected I`, and the function `f : I → ℝ`
  is represented as a total function `f : ℝ → ℝ` with continuity constrained to `I` via
  `ContinuousOn f I`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- No novel definitions are required; canonical Mathlib types are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
-- No additional helper lemmas are required; the proof reduces directly to
-- `bolzano_cauchy_zero_theorem` via the shifted function `g x = f x - γ`.

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Darboux Intermediate-Value Theorem: if `I ⊆ ℝ` is an interval (`Set.OrdConnected`),
`f : ℝ → ℝ` is continuous on `I`, `a, b ∈ I` satisfy `a < b` and `f a ≠ f b`, and `γ : ℝ` lies
strictly between `f a` and `f b`, then there exists an interior point `c ∈ Set.Ioo a b` such that
`f c = γ`.
-/
theorem darboux_intermediate_value_theorem
    (I : Set ℝ)
    (h_interval : Set.OrdConnected I)
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f I)
    (a b : ℝ)
    (ha : a ∈ I)
    (hb : b ∈ I)
    (h_order : a < b)
    (h_ne : f a ≠ f b)
    (γ : ℝ)
    (h_between : (f a < γ ∧ γ < f b) ∨ (f b < γ ∧ γ < f a)) :
    ∃ c ∈ Set.Ioo a b, f c = γ := by
  have _ := h_ne
  -- Milestone 1: Define the shifted auxiliary function `g(x) = f(x) - γ`.
  let g : ℝ → ℝ := fun x => f x - γ
  -- Milestone 2: Restrict continuity of `f` to `[a, b] ⊆ I` and deduce continuity of `g`.
  have h_sub : Set.Icc a b ⊆ I := h_interval.out ha hb
  have h_cont_f_icc : ContinuousOn f (Set.Icc a b) := h_cont.mono h_sub
  have h_cont_g : ContinuousOn g (Set.Icc a b) := h_cont_f_icc.sub continuousOn_const
  -- Milestone 3: Show that `g a` and `g b` have opposite signs (`g a * g b < 0`).
  have h_sign : g a * g b < 0 := by
    rcases h_between with ⟨h_lt_left, h_lt_right⟩ | ⟨h_lt_right, h_lt_left⟩
    · exact mul_neg_of_neg_of_pos (by dsimp [g]; linarith) (by dsimp [g]; linarith)
    · exact mul_neg_of_pos_of_neg (by dsimp [g]; linarith) (by dsimp [g]; linarith)
  -- Milestone 4: Apply the Bolzano-Cauchy Zero Theorem to `g` on `[a, b]`.
  obtain ⟨c, hc_oo, h_gc_zero⟩ := bolzano_cauchy_zero_theorem a b g h_order h_cont_g h_sign
  -- Milestone 5: Unfold `g c = 0` to conclude `f c = γ`.
  exact ⟨c, hc_oo, by dsimp [g] at h_gc_zero; linarith⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `darboux_intermediate_value_theorem` are jointly satisfiable by a
non-constant continuous function on a non-empty, nontrivial interval.
-/
lemma darboux_intermediate_value_theorem_witness :
    ∃ (I : Set ℝ) (f : ℝ → ℝ) (a b γ : ℝ),
      Set.OrdConnected I ∧
      ContinuousOn f I ∧
      a ∈ I ∧
      b ∈ I ∧
      a < b ∧
      f a ≠ f b ∧
      ((f a < γ ∧ γ < f b) ∨ (f b < γ ∧ γ < f a)) ∧
      (Set.Ioo a b).Nonempty ∧
      (∃ x₁ ∈ I, ∃ x₂ ∈ I, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc 0 2, id, 0, 2, 1, Set.ordConnected_Icc, continuousOn_id,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.darboux_intermediate_value_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms darboux_intermediate_value_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.darboux_intermediate_value_theorem_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms darboux_intermediate_value_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
