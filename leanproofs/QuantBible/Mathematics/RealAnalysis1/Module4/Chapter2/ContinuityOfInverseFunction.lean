-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ImageOfIntervalContinuous
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.StrictlyMonotonicContinuousBijections
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Continuity of the Inverse Function
# Markdown Proof: [[Proof of the Continuity of the Inverse Function]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.17
  & Corollary (ISBN: 978-0070542358); Abbott, *Understanding Analysis*, 2nd ed., 2015,
  Theorem 4.5.1 / Section 4.5 (ISBN: 978-1493927111)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  An interval `I ⊆ ℝ` is represented via `Set.OrdConnected I`, strict monotonicity on `I` is
  represented as `StrictMonoOn f I ∨ StrictAntiOn f I`, the image is `J := f '' I`, and the
  inverse is produced as a total function `g : ℝ → ℝ` satisfying both inverse identities on `I`
  and `J`, range membership `g y ∈ I`, matching strict monotonicity on `J`, and
  `ContinuousOn g J`.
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
-- `image_of_interval_continuous` and `strictly_monotonic_continuous_bijections`.

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Continuity of the Inverse Function Theorem: if `f : ℝ → ℝ` is continuous and
strictly monotonic on an interval `I ⊆ ℝ` (`Set.OrdConnected I`), then on the image `J := f '' I`
there exists an inverse function `g : ℝ → ℝ` mapping `J` into `I` that preserves the direction of
strict monotonicity and is continuous on `J`.
-/
theorem continuity_of_inverse_function
    (I : Set ℝ)
    (h_interval : Set.OrdConnected I)
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f I)
    (h_mono : StrictMonoOn f I ∨ StrictAntiOn f I) :
    let J := f '' I
    ∃ g : ℝ → ℝ,
      (∀ x ∈ I, g (f x) = x) ∧
      (∀ y ∈ J, f (g y) = y) ∧
      (∀ y ∈ J, g y ∈ I) ∧
      ((StrictMonoOn f I → StrictMonoOn g J) ∧ (StrictAntiOn f I → StrictAntiOn g J)) ∧
      ContinuousOn g J := by
  intro J
  -- Milestone 1: The image `J = f '' I` is an interval (`Set.OrdConnected`).
  have hJ_ord : Set.OrdConnected J :=
    image_of_interval_continuous I h_interval f h_cont
  -- Milestone 2: Strict monotonicity implies injectivity on `I`, so `g = Function.invFunOn f I`
  -- is a two-sided inverse mapping `J` onto `I`.
  have h_inj : Set.InjOn f I := by
    rcases h_mono with h_inc | h_dec
    · exact h_inc.injOn
    · exact h_dec.injOn
  let g : ℝ → ℝ := Function.invFunOn f I
  have h_mem : ∀ y ∈ J, g y ∈ I := by
    rintro y ⟨x, hx, rfl⟩
    exact Function.invFunOn_mem ⟨x, hx, rfl⟩
  have h_right : ∀ y ∈ J, f (g y) = y := by
    rintro y ⟨x, hx, rfl⟩
    exact Function.invFunOn_eq ⟨x, hx, rfl⟩
  have h_left : ∀ x ∈ I, g (f x) = x := by
    intro x hx
    have hfx_mem : f x ∈ J := ⟨x, hx, rfl⟩
    exact h_inj (h_mem (f x) hfx_mem) hx (h_right (f x) hfx_mem)
  -- Milestone 3: `g` inherits the same direction of strict monotonicity as `f`.
  have h_g_inc : StrictMonoOn f I → StrictMonoOn g J := by
    intro h_inc y₁ hy₁ y₂ hy₂ hlt
    by_contra h_not_lt
    push Not at h_not_lt
    have h_le : f (g y₂) ≤ f (g y₁) :=
      h_inc.monotoneOn (h_mem y₂ hy₂) (h_mem y₁ hy₁) h_not_lt
    rw [h_right y₂ hy₂, h_right y₁ hy₁] at h_le
    linarith
  have h_g_dec : StrictAntiOn f I → StrictAntiOn g J := by
    intro h_dec y₁ hy₁ y₂ hy₂ hlt
    by_contra h_not_lt
    push Not at h_not_lt
    have h_le : f (g y₂) ≤ f (g y₁) :=
      h_dec.antitoneOn (h_mem y₁ hy₁) (h_mem y₂ hy₂) h_not_lt
    rw [h_right y₂ hy₂, h_right y₁ hy₁] at h_le
    linarith
  have h_g_mono : StrictMonoOn g J ∨ StrictAntiOn g J := by
    rcases h_mono with h_inc | h_dec
    · exact Or.inl (h_g_inc h_inc)
    · exact Or.inr (h_g_dec h_dec)
  -- Milestone 4: The image `g '' J = I` is order-connected, so
  -- `strictly_monotonic_continuous_bijections` yields `ContinuousOn g J`.
  have h_g_image : g '' J = I := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact h_mem y hy
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, h_left x hx⟩
  have h_g_ord : Set.OrdConnected (g '' J) := by
    rw [h_g_image]
    exact h_interval
  have h_g_cont : ContinuousOn g J :=
    (strictly_monotonic_continuous_bijections J hJ_ord g h_g_mono).mpr h_g_ord
  exact ⟨g, h_left, h_right, h_mem, ⟨h_g_inc, h_g_dec⟩, h_g_cont⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `continuity_of_inverse_function` are jointly satisfiable by a
non-trivial strictly increasing continuous function on a non-empty interval.
-/
lemma continuity_of_inverse_function_witness :
    ∃ (I : Set ℝ) (f : ℝ → ℝ),
      Set.OrdConnected I ∧
      ContinuousOn f I ∧
      (StrictMonoOn f I ∨ StrictAntiOn f I) ∧
      I.Nonempty := by
  refine ⟨Set.Icc 0 2, fun x => 2 * x + 1, Set.ordConnected_Icc, ?_, ?_, ?_⟩
  · exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
  · refine Or.inl (fun x _ y _ hxy => ?_)
    linarith
  · exact ⟨1, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_of_inverse_function' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_of_inverse_function

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_of_inverse_function_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_of_inverse_function_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
