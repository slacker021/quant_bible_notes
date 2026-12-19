-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Continuity of Composite Functions
# Markdown Proof: [[Proof of Continuity of Composite Functions]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Proposition 9.4.13;
  Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.7 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The partial functions `f : X → Y` and `g : Y → ℝ` are represented as total functions
  `f g : ℝ → ℝ` constrained to the sets `X` and `Y` respectively, with the explicit mapping
  hypothesis `∀ x ∈ X, f x ∈ Y`.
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
-- No private helper lemmas are required for the composition chain.

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that if `f` maps `X` into `Y`, `f` is `ε`-`δ` continuous at `a ∈ X` relative to `X`,
and `g` is `ε`-`δ` continuous at `f a` relative to `Y`, then the composition `g ∘ f` is `ε`-`δ`
continuous at `a` relative to `X`.
-/
theorem continuity_of_composite_functions
    (X Y : Set ℝ)
    (f g : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ X)
    (hf_maps : ∀ x ∈ X, f x ∈ Y)
    (hf_cont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ X, |x - a| < δ → |f x - f a| < ε)
    (hg_cont : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ Y, |y - f a| < η → |g y - g (f a)| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ X, |x - a| < δ → |(g ∘ f) x - (g ∘ f) a| < ε := by
  intro ε hε_pos
  -- Milestone 1: Record that the image point `f a` lies in `Y`.
  have _hfa_Y : f a ∈ Y := hf_maps a ha
  -- Milestone 2: Apply continuity of `g` at `f a` to tolerance `ε` to obtain `η > 0`.
  obtain ⟨η, hη_pos, hη_bound⟩ := hg_cont ε hε_pos
  -- Milestone 3: Apply continuity of `f` at `a` to tolerance `η` to obtain `δ > 0`.
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hf_cont η hη_pos
  refine ⟨δ, hδ_pos, ?_⟩
  intro x hx h_x_dist
  -- Milestone 4: Bound `|f x - f a| < η` from `|x - a| < δ` on `X`.
  have h_fx_dist : |f x - f a| < η := hδ_bound x hx h_x_dist
  -- Milestone 5: Use `f x ∈ Y` to transfer the bound through `g` to obtain `|(g ∘ f) x - (g ∘ f) a| < ε`.
  have h_fx_Y : f x ∈ Y := hf_maps x hx
  have h_gfx_dist : |g (f x) - g (f a)| < ε := hη_bound (f x) h_fx_Y h_fx_dist
  exact h_gfx_dist

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `continuity_of_composite_functions` are jointly satisfiable
by non-constant affine functions over non-empty domains `X` and `Y`.
-/
lemma continuity_of_composite_functions_witness :
    ∃ (X Y : Set ℝ) (f g : ℝ → ℝ) (a : ℝ),
      a ∈ X ∧
      (∀ x ∈ X, f x ∈ Y) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ X, |x - a| < δ → |f x - f a| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
        ∀ y ∈ Y, |y - f a| < η → |g y - g (f a)| < ε) ∧
      X.Nonempty ∧
      Y.Nonempty ∧
      (∃ x₁ ∈ X, ∃ x₂ ∈ X, f x₁ ≠ f x₂) ∧
      (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, g y₁ ≠ g y₂) := by
  refine ⟨Set.univ, Set.univ, fun x => 2 * x, fun y => y + 1, 0,
    Set.mem_univ 0, fun _ _ => Set.mem_univ _, ?_, ?_,
    ⟨0, Set.mem_univ 0⟩, ⟨0, Set.mem_univ 0⟩, ?_, ?_⟩
  · intro ε hε_pos
    refine ⟨ε / 2, by linarith, ?_⟩
    intro x _ h_dist
    have h_abs : |2 * x - 2 * 0| = 2 * |x - 0| := by
      rw [show (2 * x - 2 * 0 : ℝ) = 2 * (x - 0) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only
    rw [h_abs]
    linarith
  · intro ε hε_pos
    refine ⟨ε, hε_pos, ?_⟩
    intro y _ h_dist
    simpa [sub_eq_add_neg] using h_dist
  · exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩
  · exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness lemma)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_of_composite_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_of_composite_functions

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_of_composite_functions_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_of_composite_functions_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
