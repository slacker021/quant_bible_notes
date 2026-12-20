import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Chapter 6 — Uniqueness of Primitives up to Additive Constants

Formalization of:
`src/Mathematics/Real Analysis 1/Module 5 - Differentiation/Chapter 6 - Primitives.md` (L21–30)
and
`Proofs and Derivations/Chapter 6/Proof of Uniqueness of Primitives up to Additive Constants on Connected Domains.md`.

## Main results
- `uniqueness_of_primitives`: On any nonempty convex subset (interval) `I ⊆ ℝ`, two primitives
  `F₁, F₂` of `f` differ by a unique additive constant `C : ℝ`.
- `uniqueness_of_primitives_union`: On a union `I₁ ∪ I₂` of two nonempty convex subsets
  (intervals) of `ℝ`, two primitives differ by a unique pair of constants `(C₁, C₂)` on
  `I₁` and `I₂` respectively.
- `uniqueness_of_primitives_witness`: Concrete non-vacuity witness on `[0, 1]`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.UniquenessOfPrimitives

/-! ### Zone 1: Core Definitions -/

/-- A function `F : ℝ → ℝ` is a primitive of `f : ℝ → ℝ` on `I ⊆ ℝ` if it has derivative
`f x` within `I` at every point `x ∈ I`. -/
def IsPrimitiveOn (f F : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt F (f x) I x

/-! ### Zone 2: Auxiliary Lemmas -/

/-- The difference of two primitives of `f` on `I` has zero derivative within `I`
at every point of `I`. -/
lemma isPrimitiveOn_sub_zero {f F₁ F₂ : ℝ → ℝ} {I : Set ℝ}
    (hF₁ : IsPrimitiveOn f F₁ I) (hF₂ : IsPrimitiveOn f F₂ I) :
    IsPrimitiveOn (fun _ => (0 : ℝ)) (fun x => F₁ x - F₂ x) I := by
  intro x hx
  have hsub := (hF₁ x hx).sub (hF₂ x hx)
  rw [sub_self] at hsub
  exact hsub

/-- A function with zero derivative within a convex set `I ⊆ ℝ` is constant on `I`.
Proved via Lagrange's Mean Value Theorem (`exists_hasDerivAt_eq_slope`). -/
lemma eq_of_hasDerivWithinAt_zero_of_convex {H : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hH : ∀ x ∈ I, HasDerivWithinAt H 0 I x)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    H x = H x₀ := by
  have hord : Set.OrdConnected I := hI.ordConnected
  rcases lt_trichotomy x₀ x with hlt | rfl | hgt
  · have hsub : Set.Icc x₀ x ⊆ I := hord.out hx₀ hx
    have hcont : ContinuousOn H (Set.Icc x₀ x) := fun t ht =>
      (hH t (hsub ht)).continuousWithinAt.mono hsub
    have hderiv : ∀ t ∈ Set.Ioo x₀ x, HasDerivAt H 0 t := by
      intro t ht
      have htI : t ∈ I := hsub (Set.Ioo_subset_Icc_self ht)
      have hnhds : I ∈ nhds t :=
        Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo ht)
          (Set.Subset.trans Set.Ioo_subset_Icc_self hsub)
      exact (hH t htI).hasDerivAt hnhds
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ => (0 : ℝ)) hlt hcont hderiv
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hzero : H x - H x₀ = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    exact sub_eq_zero.mp hzero
  · rfl
  · have hsub : Set.Icc x x₀ ⊆ I := hord.out hx hx₀
    have hcont : ContinuousOn H (Set.Icc x x₀) := fun t ht =>
      (hH t (hsub ht)).continuousWithinAt.mono hsub
    have hderiv : ∀ t ∈ Set.Ioo x x₀, HasDerivAt H 0 t := by
      intro t ht
      have htI : t ∈ I := hsub (Set.Ioo_subset_Icc_self ht)
      have hnhds : I ∈ nhds t :=
        Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo ht)
          (Set.Subset.trans Set.Ioo_subset_Icc_self hsub)
      exact (hH t htI).hasDerivAt hnhds
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ => (0 : ℝ)) hgt hcont hderiv
    have hne : x₀ - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
    have hzero : H x₀ - H x = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    exact (sub_eq_zero.mp hzero).symm

/-! ### Zone 3: Proposition 1 — Uniqueness on a Connected Interval -/

/-- **Uniqueness of Primitives up to Additive Constants (Proposition 1).**
Let `I ⊆ ℝ` be a nonempty convex set (non-degenerate interval) and let `F₁, F₂` be two
primitives of `f` on `I`. Then there exists a unique constant `C : ℝ` such that
`F₁ x - F₂ x = C` for all `x ∈ I`. -/
theorem uniqueness_of_primitives {f F₁ F₂ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hIne : I.Nonempty)
    (hF₁ : IsPrimitiveOn f F₁ I) (hF₂ : IsPrimitiveOn f F₂ I) :
    ∃! C : ℝ, ∀ x ∈ I, F₁ x - F₂ x = C := by
  obtain ⟨x₀, hx₀⟩ := hIne
  have hH : IsPrimitiveOn (fun _ => (0 : ℝ)) (fun x => F₁ x - F₂ x) I :=
    isPrimitiveOn_sub_zero hF₁ hF₂
  refine ⟨F₁ x₀ - F₂ x₀, ?_, ?_⟩
  · intro x hx
    exact eq_of_hasDerivWithinAt_zero_of_convex hI hH hx₀ hx
  · intro C hC
    exact (hC x₀ hx₀).symm

/-! ### Zone 4: Proposition 2 — Disconnected Two-Interval Case -/

/-- **Uniqueness on Each Component of a Disconnected Two-Interval Union (Proposition 2).**
If `E = I₁ ∪ I₂` is a union of two nonempty convex sets (intervals) `I₁, I₂ ⊆ ℝ` and
`F₁, F₂` are two primitives of `f` on `E`, then there exist unique constants `C₁, C₂ : ℝ`
such that `F₁ x - F₂ x = C₁` for all `x ∈ I₁` and `F₁ x - F₂ x = C₂` for all `x ∈ I₂`. -/
theorem uniqueness_of_primitives_union {f F₁ F₂ : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hI₁ : Convex ℝ I₁) (hI₂ : Convex ℝ I₂)
    (hI₁ne : I₁.Nonempty) (hI₂ne : I₂.Nonempty)
    (hF₁ : IsPrimitiveOn f F₁ (I₁ ∪ I₂)) (hF₂ : IsPrimitiveOn f F₂ (I₁ ∪ I₂)) :
    (∃! C₁ : ℝ, ∀ x ∈ I₁, F₁ x - F₂ x = C₁) ∧
    (∃! C₂ : ℝ, ∀ x ∈ I₂, F₁ x - F₂ x = C₂) := by
  have hF₁₁ : IsPrimitiveOn f F₁ I₁ := fun x hx =>
    (hF₁ x (Set.mem_union_left I₂ hx)).mono Set.subset_union_left
  have hF₂₁ : IsPrimitiveOn f F₂ I₁ := fun x hx =>
    (hF₂ x (Set.mem_union_left I₂ hx)).mono Set.subset_union_left
  have hF₁₂ : IsPrimitiveOn f F₁ I₂ := fun x hx =>
    (hF₁ x (Set.mem_union_right I₁ hx)).mono Set.subset_union_right
  have hF₂₂ : IsPrimitiveOn f F₂ I₂ := fun x hx =>
    (hF₂ x (Set.mem_union_right I₁ hx)).mono Set.subset_union_right
  exact ⟨uniqueness_of_primitives hI₁ hI₁ne hF₁₁ hF₂₁,
         uniqueness_of_primitives hI₂ hI₂ne hF₁₂ hF₂₂⟩

/-! ### Zone 5: Non-Vacuity Witness -/

/-- Non-vacuity witness: `F₁(x) = x² + 3` and `F₂(x) = x² - 1` are both primitives of
`f(x) = 2x` on `[0, 1]`, and differ by the constant `C = 4`. -/
theorem uniqueness_of_primitives_witness :
    ∃ (I : Set ℝ) (f F₁ F₂ : ℝ → ℝ),
      Convex ℝ I ∧ I.Nonempty ∧
      IsPrimitiveOn f F₁ I ∧ IsPrimitiveOn f F₂ I ∧
      (∃! C : ℝ, ∀ x ∈ I, F₁ x - F₂ x = C) := by
  refine ⟨Set.Icc 0 1, fun x => 2 * x, fun x => x ^ 2 + 3, fun x => x ^ 2 - 1,
    convex_Icc 0 1, ⟨0, Set.left_mem_Icc.mpr (by norm_num)⟩, ?_, ?_, ?_⟩
  · intro x _
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 3) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (3 : ℝ)
    exact h1.hasDerivWithinAt
  · intro x _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
    exact h2.hasDerivWithinAt
  · refine ⟨4, ?_, ?_⟩
    · intro x _
      ring
    · intro C hC
      have := hC 0 (Set.left_mem_Icc.mpr (by norm_num))
      linarith

/-! ### Zone 6: Compatibility & API Summary -/
-- All declarations are kept inside the chapter namespace.

/-! ### Zone 7: Verification Entrypoint -/
-- Axioms and sensitivity counterexamples live in Checks/UniquenessOfPrimitivesCheck.lean.

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.UniquenessOfPrimitives
