-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.DarbouxIntermediateValueTheorem
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Image of an Interval under Continuous Mappings
# Markdown Proof: [[Proof of the Image of an Interval under Continuous Mappings]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.23
  & Corollary (ISBN: 978-0070542358); Abbott, *Understanding Analysis*, 2nd ed., 2015,
  Theorem 4.5.1 (ISBN: 978-1493927111)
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
-- `darboux_intermediate_value_theorem` on the closed interval between preimages.

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that the image of an interval under a continuous real-valued function is an interval:
if `I ⊆ ℝ` satisfies `Set.OrdConnected I` and `f : ℝ → ℝ` is continuous on `I`, then `f '' I`
satisfies `Set.OrdConnected (f '' I)`.
-/
theorem image_of_interval_continuous
    (I : Set ℝ)
    (h_interval : Set.OrdConnected I)
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f I) :
    Set.OrdConnected (f '' I) := by
  refine ⟨fun y₁ hy₁ y₂ hy₂ γ hγ => ?_⟩
  -- Handle the endpoint cases `γ = y₁` and `γ = y₂`.
  rcases eq_or_lt_of_le hγ.1 with rfl | h_lt_left
  · exact hy₁
  rcases eq_or_lt_of_le hγ.2 with rfl | h_lt_right
  · exact hy₂
  -- Milestone 1: Extract preimages `x₁, x₂ ∈ I` with `f x₁ = y₁` and `f x₂ = y₂`.
  obtain ⟨x₁, hx₁, hfx₁⟩ := hy₁
  obtain ⟨x₂, hx₂, hfx₂⟩ := hy₂
  have h_ne_y : y₁ ≠ y₂ := ne_of_lt (lt_trans h_lt_left h_lt_right)
  have h_ne_x : x₁ ≠ x₂ := by
    intro h_eq
    apply h_ne_y
    rw [← hfx₁, ← hfx₂, h_eq]
  -- Milestone 2: Apply `darboux_intermediate_value_theorem` on `[min x₁ x₂, max x₁ x₂] ⊆ I`.
  rcases lt_or_gt_of_ne h_ne_x with h_xlt | h_xgt
  · have h_sub : Set.Icc x₁ x₂ ⊆ I := h_interval.out hx₁ hx₂
    have h_cont_sub : ContinuousOn f (Set.Icc x₁ x₂) := h_cont.mono h_sub
    have h_ne_f : f x₁ ≠ f x₂ := by rw [hfx₁, hfx₂]; exact h_ne_y
    have h_between : (f x₁ < γ ∧ γ < f x₂) ∨ (f x₂ < γ ∧ γ < f x₁) :=
      Or.inl ⟨by rw [hfx₁]; exact h_lt_left, by rw [hfx₂]; exact h_lt_right⟩
    obtain ⟨c, hc_oo, hfc⟩ := darboux_intermediate_value_theorem
      (Set.Icc x₁ x₂) Set.ordConnected_Icc f h_cont_sub x₁ x₂
      ⟨le_rfl, h_xlt.le⟩ ⟨h_xlt.le, le_rfl⟩ h_xlt h_ne_f γ h_between
    -- Milestone 3: Conclude `γ = f c ∈ f '' I`.
    exact ⟨c, h_sub ⟨hc_oo.1.le, hc_oo.2.le⟩, hfc⟩
  · have h_sub : Set.Icc x₂ x₁ ⊆ I := h_interval.out hx₂ hx₁
    have h_cont_sub : ContinuousOn f (Set.Icc x₂ x₁) := h_cont.mono h_sub
    have h_ne_f : f x₂ ≠ f x₁ := by rw [hfx₁, hfx₂]; exact h_ne_y.symm
    have h_between : (f x₂ < γ ∧ γ < f x₁) ∨ (f x₁ < γ ∧ γ < f x₂) :=
      Or.inr ⟨by rw [hfx₁]; exact h_lt_left, by rw [hfx₂]; exact h_lt_right⟩
    obtain ⟨c, hc_oo, hfc⟩ := darboux_intermediate_value_theorem
      (Set.Icc x₂ x₁) Set.ordConnected_Icc f h_cont_sub x₂ x₁
      ⟨le_rfl, h_xgt.le⟩ ⟨h_xgt.le, le_rfl⟩ h_xgt h_ne_f γ h_between
    -- Milestone 3: Conclude `γ = f c ∈ f '' I`.
    exact ⟨c, h_sub ⟨hc_oo.1.le, hc_oo.2.le⟩, hfc⟩

/--
Degenerate case corollary: the image of the empty set is the empty set.
-/
theorem image_of_empty_interval
    (I : Set ℝ)
    (h_empty : I = ∅)
    (f : ℝ → ℝ) :
    f '' I = ∅ := by
  rw [h_empty]
  exact Set.image_empty f

/--
Degenerate case corollary: if `I` is non-empty and `f` is constant on `I`, then `f '' I` is a
singleton.
-/
theorem image_of_interval_const
    (I : Set ℝ)
    (h_nonempty : I.Nonempty)
    (f : ℝ → ℝ)
    (h_const : ∃ k : ℝ, ∀ x ∈ I, f x = k) :
    ∃ c : ℝ, f '' I = {c} := by
  obtain ⟨x₀, hx₀⟩ := h_nonempty
  obtain ⟨k, hk⟩ := h_const
  refine ⟨k, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hk x hx
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    exact ⟨x₀, hx₀, by rw [hk x₀ hx₀, hy]⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `image_of_interval_continuous` are jointly satisfiable by a
non-constant continuous function on a non-empty, nontrivial interval.
-/
lemma image_of_interval_continuous_witness :
    ∃ (I : Set ℝ) (f : ℝ → ℝ),
      Set.OrdConnected I ∧
      ContinuousOn f I ∧
      I.Nonempty ∧
      (∃ x₁ ∈ I, ∃ x₂ ∈ I, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc 0 2, id, Set.ordConnected_Icc, continuousOn_id, ?_, ?_⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.image_of_interval_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms image_of_interval_continuous

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.image_of_empty_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms image_of_empty_interval

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.image_of_interval_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms image_of_interval_const

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.image_of_interval_continuous_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms image_of_interval_continuous_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
