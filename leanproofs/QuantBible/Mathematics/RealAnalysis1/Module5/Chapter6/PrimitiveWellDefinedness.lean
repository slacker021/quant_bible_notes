/-
QuantBible — Lean 4 Formalization
Module 5 / Chapter 6: Primitive Well-Definedness and Properties
Backlink: [[Proof of Primitive Well-Definedness and Properties]]
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Primitive Well-Definedness and Properties

Formalizes the definition of a primitive (antiderivative) on a subset `I ⊆ ℝ`
using `HasDerivWithinAt`, the indefinite integral set `D⁻¹({f})`, continuity
of primitives (Proposition 1), and the two operational identities (Proposition 2):

1. On a convex set `I ⊆ ℝ` with `UniqueDiffOn ℝ I` (in particular, any
   non-degenerate interval), for any differentiable `F : ℝ → ℝ` on `I`,
   `{G | ∀ x ∈ I, HasDerivWithinAt G (derivWithin F I x) I x}` equals
   `{F + C | C : ℝ}` (up to equality on `I`).
2. For any `G` in the indefinite integral of `f` on `I`, differentiating `G`
   within `I` recovers `f` at every point of `I`.
-/

-- Zone 1: Namespace & Module Documentation
namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PrimitiveWellDefinedness

open Set

-- Zone 2: Definitions (Primitive & Indefinite Integral)
/-- `F` is a primitive (antiderivative) of `f` on `I` if at every `x ∈ I`,
`F` has derivative `f x` within `I`. -/
def IsPrimitiveOn (F f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt F (f x) I x

/-- The indefinite integral of `f` on `I`, defined as the set of all primitives
of `f` on `I`. -/
def indefiniteIntegral (f : ℝ → ℝ) (I : Set ℝ) : Set (ℝ → ℝ) :=
  { F : ℝ → ℝ | IsPrimitiveOn F f I }

-- Zone 3: Helper Lemmas
/-- Every primitive of `f` on `I` is differentiable on `I`. -/
lemma isPrimitiveOn_differentiableOn {F f : ℝ → ℝ} {I : Set ℝ}
    (hF : IsPrimitiveOn F f I) : DifferentiableOn ℝ F I :=
  fun x hx => (hF x hx).differentiableWithinAt

/-- On a set with unique derivatives, the `derivWithin` of a primitive equals `f`. -/
lemma isPrimitiveOn_derivWithin_eq {F f : ℝ → ℝ} {I : Set ℝ}
    (hU : UniqueDiffOn ℝ I) (hF : IsPrimitiveOn F f I) {x : ℝ} (hx : x ∈ I) :
    derivWithin F I x = f x :=
  (hF x hx).derivWithin (hU x hx)

/-- Shifting a primitive by any additive constant yields another primitive. -/
lemma isPrimitiveOn_add_const {F f : ℝ → ℝ} {I : Set ℝ}
    (hF : IsPrimitiveOn F f I) (C : ℝ) :
    IsPrimitiveOn (fun x => F x + C) f I := by
  intro x hx
  exact (hF x hx).add_const C

-- Zone 4: Main Theorems
/-- Proposition 1: Every primitive of `f` on `I` is continuous on `I`. -/
theorem primitive_continuousOn {F f : ℝ → ℝ} {I : Set ℝ}
    (hF : IsPrimitiveOn F f I) : ContinuousOn F I :=
  (isPrimitiveOn_differentiableOn hF).continuousOn

/-- Proposition 2, Claim 1 (set equality on `I`): On a nonempty convex set `I ⊆ ℝ`
with `UniqueDiffOn ℝ I`, a function `G` is a primitive of `derivWithin F I` on `I`
if and only if `G` agrees with `F + C` on `I` for some constant `C : ℝ`. -/
theorem indefiniteIntegral_derivWithin_eq {F G : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (hU : UniqueDiffOn ℝ I)
    (hF : DifferentiableOn ℝ F I) :
    G ∈ indefiniteIntegral (derivWithin F I) I ↔
      ∃ C : ℝ, ∀ x ∈ I, G x = F x + C := by
  constructor
  · intro hG
    by_cases hne : I.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨G x₀ - F x₀, ?_⟩
      intro x hx
      have hsub : ∀ t ∈ I, HasDerivWithinAt (fun u => G u - F u) 0 I t := by
        intro t ht
        have hGt : HasDerivWithinAt G (derivWithin F I t) I t := hG t ht
        have hFt : HasDerivWithinAt F (derivWithin F I t) I t :=
          (hF t ht).hasDerivWithinAt
        have hsub := hGt.sub hFt
        rw [sub_self] at hsub
        exact hsub
      have hconst := hconv.is_const_of_fderivWithin_eq_zero
        (fun t ht => (hsub t ht).differentiableWithinAt)
        (fun t ht => by
          rw [(hsub t ht).hasFDerivWithinAt.fderivWithin (hU t ht)]
          ext
          simp)
        hx hx₀
      linarith
    · refine ⟨0, ?_⟩
      intro x hx
      exact absurd ⟨x, hx⟩ hne
  · rintro ⟨C, hC⟩ x hx
    have hFC : HasDerivWithinAt (fun t => F t + C) (derivWithin F I x) I x :=
      (hF x hx).hasDerivWithinAt.add_const C
    exact hFC.congr (fun t ht => hC t ht) (hC x hx)

/-- Proposition 2, Claim 2: Differentiating any member of `indefiniteIntegral f I`
within `I` recovers `f` identically on `I`. -/
theorem derivWithin_of_mem_indefiniteIntegral {f G : ℝ → ℝ} {I : Set ℝ}
    (hU : UniqueDiffOn ℝ I) (hG : G ∈ indefiniteIntegral f I) :
    ∀ x ∈ I, derivWithin G I x = f x :=
  fun _ hx => isPrimitiveOn_derivWithin_eq hU hG hx

-- Zone 5: Corollaries
/-- On a nonempty convex set with unique derivatives, the indefinite integral of
`derivWithin F I` coincides (up to equality on `I`) with `{F + C | C : ℝ}`. -/
theorem mem_indefiniteIntegral_derivWithin_iff {F : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (hU : UniqueDiffOn ℝ I)
    (hF : DifferentiableOn ℝ F I) :
    indefiniteIntegral (derivWithin F I) I =
      { G : ℝ → ℝ | ∃ C : ℝ, ∀ x ∈ I, G x = F x + C } := by
  ext G
  exact indefiniteIntegral_derivWithin_eq hconv hU hF

/-- A primitive `G` of `f` on `I` satisfies `HasDerivWithinAt G (f x) I x` at every `x ∈ I`. -/
theorem hasDerivWithinAt_of_mem_indefiniteIntegral {f G : ℝ → ℝ} {I : Set ℝ}
    (hG : G ∈ indefiniteIntegral f I) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt G (f x) I x :=
  hG x hx

-- Zone 6: Non-Vacuity Witness
/-- Non-vacuity witness: `x ↦ x ^ 2 / 2` is a primitive of `id` on `Set.Icc 0 1`,
is continuous on `[0, 1]`, and its `derivWithin` recovers `id` on `[0, 1]`. -/
example :
    (fun x : ℝ => x ^ 2 / 2) ∈ indefiniteIntegral id (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn (fun x : ℝ => x ^ 2 / 2) (Set.Icc (0 : ℝ) 1) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin (fun t : ℝ => t ^ 2 / 2) (Set.Icc 0 1) x = x := by
  have hprim : IsPrimitiveOn (fun x : ℝ => x ^ 2 / 2) id (Set.Icc (0 : ℝ) 1) := by
    intro x _
    have h : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      simpa [mul_div_cancel_left₀] using h1.div_const 2
    exact h.hasDerivWithinAt
  have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  exact ⟨hprim, primitive_continuousOn hprim, derivWithin_of_mem_indefiniteIntegral hU hprim⟩

-- Zone 7: Smoke Test / Exports Summary
example {F f : ℝ → ℝ} {I : Set ℝ} (hF : IsPrimitiveOn F f I) : ContinuousOn F I :=
  primitive_continuousOn hF

example {f G : ℝ → ℝ} {I : Set ℝ} (hU : UniqueDiffOn ℝ I)
    (hG : G ∈ indefiniteIntegral f I) :
    ∀ x ∈ I, derivWithin G I x = f x :=
  derivWithin_of_mem_indefiniteIntegral hU hG

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PrimitiveWellDefinedness
