-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ImageOfIntervalContinuous
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Strictly Monotonic Continuous Bijections
# Markdown Proof: [[Proof of Strictly Monotonic Continuous Bijections]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.17
  & Corollary (ISBN: 978-0070542358); Abbott, *Understanding Analysis*, 2nd ed., 2015,
  Section 4.5 (ISBN: 978-1493927111)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  An interval `I ⊆ ℝ` is represented via `Set.OrdConnected I`, strict monotonicity on `I` is
  represented as `StrictMonoOn f I ∨ StrictAntiOn f I`, and the equivalence states
  `ContinuousOn f I ↔ Set.OrdConnected (f '' I)`.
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
private lemma continuousOn_of_strictMonoOn_ordConnected_image
    (I : Set ℝ)
    (f : ℝ → ℝ)
    (h_mono : StrictMonoOn f I)
    (h_ord : Set.OrdConnected (f '' I)) :
    ContinuousOn f I := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Milestone 1: Obtain a left margin `δ₁ > 0` ensuring `f x₀ - ε < f x` for `x ∈ I` with
  -- `x₀ - δ₁ < x`.
  have h_left : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x ∈ I, x₀ - δ₁ < x → f x₀ - ε < f x := by
    by_cases h_ex : ∃ x₁ ∈ I, x₁ < x₀
    · obtain ⟨x₁, hx₁, hx₁_lt⟩ := h_ex
      have hfx₁_lt : f x₁ < f x₀ := h_mono hx₁ hx₀ hx₁_lt
      by_cases h_le : f x₀ - ε ≤ f x₁
      · refine ⟨x₀ - x₁, by linarith, fun x hx hgt => ?_⟩
        have hx₁_lt_x : x₁ < x := by linarith
        linarith [h_mono hx₁ hx hx₁_lt_x]
      · push Not at h_le
        have h_mem : f x₀ - ε ∈ f '' I :=
          h_ord.out ⟨x₁, hx₁, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨h_le.le, by linarith⟩
        obtain ⟨a, ha, hfa⟩ := h_mem
        have ha_lt : a < x₀ := by
          by_contra h_ge
          push Not at h_ge
          have := h_mono.monotoneOn hx₀ ha h_ge
          linarith
        refine ⟨x₀ - a, by linarith, fun x hx hgt => ?_⟩
        have ha_lt_x : a < x := by linarith
        linarith [h_mono ha hx ha_lt_x]
    · push Not at h_ex
      refine ⟨1, by norm_num, fun x hx _ => ?_⟩
      linarith [h_mono.monotoneOn hx₀ hx (h_ex x hx)]
  -- Milestone 2: Obtain a right margin `δ₂ > 0` ensuring `f x < f x₀ + ε` for `x ∈ I` with
  -- `x < x₀ + δ₂`.
  have h_right : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ x ∈ I, x < x₀ + δ₂ → f x < f x₀ + ε := by
    by_cases h_ex : ∃ x₂ ∈ I, x₀ < x₂
    · obtain ⟨x₂, hx₂, hx₂_gt⟩ := h_ex
      have hfx₂_gt : f x₀ < f x₂ := h_mono hx₀ hx₂ hx₂_gt
      by_cases h_le : f x₂ ≤ f x₀ + ε
      · refine ⟨x₂ - x₀, by linarith, fun x hx hlt => ?_⟩
        have hx_lt_x₂ : x < x₂ := by linarith
        linarith [h_mono hx hx₂ hx_lt_x₂]
      · push Not at h_le
        have h_mem : f x₀ + ε ∈ f '' I :=
          h_ord.out ⟨x₀, hx₀, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨by linarith, h_le.le⟩
        obtain ⟨b, hb, hfb⟩ := h_mem
        have hb_gt : x₀ < b := by
          by_contra h_le_b
          push Not at h_le_b
          have := h_mono.monotoneOn hb hx₀ h_le_b
          linarith
        refine ⟨b - x₀, by linarith, fun x hx hlt => ?_⟩
        have hx_lt_b : x < b := by linarith
        linarith [h_mono hx hb hx_lt_b]
    · push Not at h_ex
      refine ⟨1, by norm_num, fun x hx _ => ?_⟩
      linarith [h_mono.monotoneOn hx hx₀ (h_ex x hx)]
  -- Milestone 3: Combine both margins with `δ = min δ₁ δ₂`.
  obtain ⟨δ₁, hδ₁, h_bound_left⟩ := h_left
  obtain ⟨δ₂, hδ₂, h_bound_right⟩ := h_right
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdist => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have h1 : x₀ - δ₁ < x := by linarith [min_le_left δ₁ δ₂]
  have h2 : x < x₀ + δ₂ := by linarith [min_le_right δ₁ δ₂]
  constructor
  · linarith [h_bound_left x hx h1]
  · linarith [h_bound_right x hx h2]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a strictly monotonic function on an interval `I ⊆ ℝ` is continuous on `I` if and
only if its image `f '' I` is an interval (`Set.OrdConnected`).
-/
theorem strictly_monotonic_continuous_bijections
    (I : Set ℝ)
    (h_interval : Set.OrdConnected I)
    (f : ℝ → ℝ)
    (h_mono : StrictMonoOn f I ∨ StrictAntiOn f I) :
    ContinuousOn f I ↔ Set.OrdConnected (f '' I) := by
  constructor
  · -- Forward direction: direct application of `image_of_interval_continuous`.
    intro h_cont
    exact image_of_interval_continuous I h_interval f h_cont
  · -- Backward direction: split into strictly increasing and strictly decreasing cases.
    intro h_ord
    rcases h_mono with h_inc | h_dec
    · exact continuousOn_of_strictMonoOn_ordConnected_image I f h_inc h_ord
    · let g : ℝ → ℝ := fun x => -f x
      have h_inc_g : StrictMonoOn g I := fun x hx y hy hxy => neg_lt_neg (h_dec hx hy hxy)
      have h_ord_g : Set.OrdConnected (g '' I) := by
        refine ⟨fun y₁ hy₁ y₂ hy₂ γ hγ => ?_⟩
        obtain ⟨x₁, hx₁, rfl⟩ := hy₁
        obtain ⟨x₂, hx₂, rfl⟩ := hy₂
        have h_mem : -γ ∈ f '' I :=
          h_ord.out ⟨x₂, hx₂, rfl⟩ ⟨x₁, hx₁, rfl⟩ ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
        obtain ⟨c, hc, hfc⟩ := h_mem
        exact ⟨c, hc, by dsimp only [g]; linarith⟩
      have h_cont_g : ContinuousOn g I :=
        continuousOn_of_strictMonoOn_ordConnected_image I g h_inc_g h_ord_g
      have h_eq : f = fun x => -g x := by
        funext x
        dsimp only [g]
        ring
      rw [h_eq]
      exact h_cont_g.neg

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `strictly_monotonic_continuous_bijections` are jointly satisfiable
by a non-trivial strictly increasing continuous function on a non-empty interval.
-/
lemma strictly_monotonic_continuous_bijections_witness :
    ∃ (I : Set ℝ) (f : ℝ → ℝ),
      Set.OrdConnected I ∧
      (StrictMonoOn f I ∨ StrictAntiOn f I) ∧
      ContinuousOn f I ∧
      I.Nonempty := by
  refine ⟨Set.Icc 0 2, id, Set.ordConnected_Icc, ?_, continuousOn_id, ?_⟩
  · exact Or.inl (fun _ _ _ _ hxy => hxy)
  · exact ⟨1, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.strictly_monotonic_continuous_bijections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strictly_monotonic_continuous_bijections

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.strictly_monotonic_continuous_bijections_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strictly_monotonic_continuous_bijections_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
