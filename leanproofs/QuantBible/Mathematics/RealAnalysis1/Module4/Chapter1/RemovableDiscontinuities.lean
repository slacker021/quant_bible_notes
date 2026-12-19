-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 1
# Target: Proposition: Removable Discontinuities and Continuous Extensions
# Markdown Proof: [[Proof of Removable Discontinuities and Continuous Extensions]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Section 9.4
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The accumulation point hypothesis `a ∈ E ∩ E'` is expressed as `a ∈ E` together with its
  metric equivalent `∀ δ₀ : ℝ, 0 < δ₀ → ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ₀`.
  The functional limit `lim_{E ∋ x → a} f(x) = L` is expressed in its punctured metric
  `ε`-`δ` form. The function `f : E → ℝ` is represented as a total function `f : ℝ → ℝ`
  constrained to `E`. The modified function `f̄` is realized by `removableExtension f a L`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the pointwise modification of a real-valued function `f : ℝ → ℝ` at a point `a : ℝ`
by assigning the value `L : ℝ` at `a` and leaving all other points unchanged.

**Reference:** Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Section 9.4.
-/
noncomputable def removableExtension (f : ℝ → ℝ) (a L : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x = a then L else f x

/--
Verifies that `removableExtension f a L` evaluates to `L` at the distinguished point `a`.
-/
lemma removableExtension_self (f : ℝ → ℝ) (a L : ℝ) :
    removableExtension f a L a = L := by
  unfold removableExtension
  simp

/--
Verifies that `removableExtension f a L` coincides with `f` at every point distinct from `a`.
-/
lemma removableExtension_ne (f : ℝ → ℝ) (a L x : ℝ) (hx : x ≠ a) :
    removableExtension f a L x = f x := by
  unfold removableExtension
  simp [hx]

/--
Verifies that `removableExtension f a L` reduces identically to `f` when `L = f a`.
-/
lemma removableExtension_eq_self (f : ℝ → ℝ) (a : ℝ) :
    removableExtension f a (f a) = f := by
  funext x
  by_cases h_eq : x = a
  · rw [h_eq, removableExtension_self]
  · rw [removableExtension_ne f a (f a) x h_eq]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the absolute difference of a real number with itself is zero.
-/
private lemma abs_self_sub_eq_zero (y : ℝ) : |y - y| = 0 := by
  rw [sub_self, abs_zero]

/--
Establishes that two distinct real numbers have strictly positive absolute difference.
-/
private lemma abs_sub_pos_of_ne (x a : ℝ) (h_ne : x ≠ a) : 0 < |x - a| :=
  abs_pos.mpr (sub_ne_zero.mpr h_ne)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that if `f : ℝ → ℝ` has a finite punctured `ε`-`δ` limit `L` at an accumulation
point `a ∈ E` with `L ≠ f a`, then the modified function `removableExtension f a L` is
continuous at `a` on `E` in the metric `ε`-`δ` sense.
-/
theorem removable_discontinuity_continuous_extension
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a L : ℝ)
    (h_mem : a ∈ E)
    (h_accum : ∀ δ₀ : ℝ, 0 < δ₀ → ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ₀)
    (h_limit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε)
    (h_ne : L ≠ f a) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, |x - a| < δ → |removableExtension f a L x - removableExtension f a L a| < ε := by
  -- Milestone 1: Record ambient hypotheses for clarity and linter compliance.
  have _ : a ∈ E := h_mem
  have _ := h_accum
  have _ : L ≠ f a := h_ne
  -- Milestone 2: Evaluate the modified function at `a`.
  have h_ext_a : removableExtension f a L a = L := removableExtension_self f a L
  -- Milestone 3: Fix an arbitrary error tolerance `ε > 0` and extract `δ > 0` from the limit.
  intro ε h_ε_pos
  obtain ⟨δ, h_δ_pos, h_bound⟩ := h_limit ε h_ε_pos
  refine ⟨δ, h_δ_pos, ?_⟩
  -- Milestone 4: Analyze an arbitrary `x ∈ E` satisfying `|x - a| < δ` by cases on `x = a`.
  intro x hx h_dist
  by_cases h_eq : x = a
  · -- Case `x = a`: the deviation vanishes identically.
    calc
      |removableExtension f a L x - removableExtension f a L a|
          = |removableExtension f a L a - removableExtension f a L a| := by rw [h_eq]
      _ = 0 := abs_self_sub_eq_zero (removableExtension f a L a)
      _ < ε := h_ε_pos
  · -- Case `x ≠ a`: apply the punctured limit bound using agreement on `E \ {a}`.
    have h_pos_dist : 0 < |x - a| := abs_sub_pos_of_ne x a h_eq
    have h_ext_x : removableExtension f a L x = f x := removableExtension_ne f a L x h_eq
    calc
      |removableExtension f a L x - removableExtension f a L a|
          = |f x - L| := by rw [h_ext_x, h_ext_a]
      _ < ε := h_bound x hx h_pos_dist h_dist

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `removable_discontinuity_continuous_extension` are jointly
satisfiable by a non-constant function on a non-empty, nontrivial domain with an accumulation
point and a genuine removable discontinuity.
-/
lemma removable_discontinuity_continuous_extension_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a L : ℝ),
      a ∈ E ∧
      (∀ δ₀ : ℝ, 0 < δ₀ → ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ₀) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε) ∧
      L ≠ f a ∧
      E.Nonempty ∧
      E.Nontrivial ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  classical
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  refine ⟨Set.univ, f, 0, 0, Set.mem_univ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Certify that `0` is an accumulation point of `Set.univ`.
    intro δ₀ h_δ₀_pos
    refine ⟨δ₀ / 2, Set.mem_univ _, ?_, ?_⟩
    · rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    · rw [sub_zero, abs_of_pos (by linarith)]
      linarith
  · -- Certify that the punctured limit of `f` at `0` equals `0`.
    intro ε h_ε_pos
    refine ⟨1, by norm_num, ?_⟩
    intro x _ h_pos_dist _
    have hx_ne : x ≠ 0 := by
      intro h_eq
      rw [h_eq, sub_self, abs_zero] at h_pos_dist
      linarith
    change |(if x = 0 then (1 : ℝ) else 0) - 0| < ε
    simp only [sub_zero, hx_ne, ↓reduceIte, abs_zero]
    exact h_ε_pos
  · -- Certify `L ≠ f a`, that is, `0 ≠ 1`.
    change (0 : ℝ) ≠ if (0 : ℝ) = 0 then 1 else 0
    norm_num
  · -- Certify `E.Nonempty`.
    exact ⟨0, Set.mem_univ 0⟩
  · -- Certify `E.Nontrivial`.
    exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩
  · -- Certify that `f` is non-constant on `E`.
    refine ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, ?_⟩
    change (if (0 : ℝ) = 0 then (1 : ℝ) else 0) ≠ (if (1 : ℝ) = 0 then 1 else 0)
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.removableExtension_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms removableExtension_self

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.removableExtension_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms removableExtension_ne

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.removableExtension_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms removableExtension_eq_self

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.removable_discontinuity_continuous_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms removable_discontinuity_continuous_extension

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.removable_discontinuity_continuous_extension_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms removable_discontinuity_continuous_extension_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
