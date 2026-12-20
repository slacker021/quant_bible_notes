import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Linearity of Primitives

Formalization of Chapter 6, Statement 5 (`LinearityOfPrimitives`):
* **Proposition 1**: If `F` is a primitive of `f` and `G` is a primitive of `g` on a
  non-degenerate interval `I`, then `α • F + β • G` is a primitive of `α • f + β • g` on `I`.
  Moreover, when `(α, β) ≠ (0, 0)`, the indefinite integral satisfies the exact Minkowski
  set equality (up to equality on `I`):
  `∫ (α f + β g) = α ∫ f + β ∫ g`.
* **Proposition 2**: Finite sum extension of linearity of primitives.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.LinearityOfPrimitives

/-! ## Zone 1: Core Definitions -/

/-- `F` is a primitive (antiderivative) of `f` on `I`. -/
def IsPrimitiveOn (I : Set ℝ) (F f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt F (f x) I x

/-- The indefinite integral of `f` on `I`, i.e., the set of all primitives of `f` on `I`. -/
def IndefiniteIntegral (I : Set ℝ) (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  { F | IsPrimitiveOn I F f }

/-- A non-degenerate real interval: order-connected (hence convex) and nontrivial. -/
def IsNonDegenerateInterval (I : Set ℝ) : Prop :=
  Set.OrdConnected I ∧ I.Nontrivial

/-- Minkowski linear combination of two indefinite integrals on `I`, modulo equality on `I`. -/
def MinkowskiLinComb (I : Set ℝ) (α β : ℝ) (f g : ℝ → ℝ) : Set (ℝ → ℝ) :=
  { H | ∃ F ∈ IndefiniteIntegral I f, ∃ G ∈ IndefiniteIntegral I g,
      ∀ x ∈ I, H x = α * F x + β * G x }

/-! ## Zone 2: Algebraic Lemmas for `IsPrimitiveOn` -/

/-- Adding a constant preserves being a primitive on `I`. -/
lemma isPrimitiveOn_add_const {I : Set ℝ} {F f : ℝ → ℝ} (hF : IsPrimitiveOn I F f) (C : ℝ) :
    IsPrimitiveOn I (fun x => F x + C) f := by
  intro x hx
  exact (hF x hx).add_const C

/-- Scalar multiple of a primitive is a primitive of the scalar multiple. -/
lemma isPrimitiveOn_const_mul {I : Set ℝ} {F f : ℝ → ℝ} (hF : IsPrimitiveOn I F f) (α : ℝ) :
    IsPrimitiveOn I (fun x => α * F x) (fun x => α * f x) := by
  intro x hx
  exact (hF x hx).const_mul α

/-- Sum of two primitives is a primitive of the sum. -/
lemma isPrimitiveOn_add {I : Set ℝ} {F G f g : ℝ → ℝ}
    (hF : IsPrimitiveOn I F f) (hG : IsPrimitiveOn I G g) :
    IsPrimitiveOn I (fun x => F x + G x) (fun x => f x + g x) := by
  intro x hx
  exact (hF x hx).add (hG x hx)

/-- Any constant function is a primitive of the zero function on `I`. -/
lemma isPrimitiveOn_const_zero (I : Set ℝ) (C : ℝ) :
    IsPrimitiveOn I (fun _ => C) (fun _ => 0) := by
  intro x _
  exact hasDerivWithinAt_const x I C

/-! ## Zone 3: Uniqueness up to an Additive Constant on Intervals -/

/-- On a non-degenerate interval `I`, any function with zero derivative within `I`
is constant on `I`. -/
lemma eq_const_of_isPrimitiveOn_zero {I : Set ℝ} (hI : IsNonDegenerateInterval I)
    {H : ℝ → ℝ} (hH : IsPrimitiveOn I H (fun _ => 0)) :
    ∃ C : ℝ, ∀ x ∈ I, H x = C := by
  have hsub : ∀ x ∈ I, ∀ y ∈ I, H x = H y := by
    intro x hx y hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hIcc : Set.Icc x y ⊆ I := hI.1.out hx hy
      have hcont : ContinuousOn H (Set.Icc x y) := fun t ht =>
        (hH t (hIcc ht)).continuousWithinAt.mono hIcc
      have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt H 0 t := fun t ht =>
        (hH t (hIcc (Set.Ioo_subset_Icc_self ht))).hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
            (Set.Subset.trans Set.Ioo_subset_Icc_self hIcc))
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ => (0 : ℝ)) hlt hcont hderiv
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right hne]
    · rfl
    · have hIcc : Set.Icc y x ⊆ I := hI.1.out hy hx
      have hcont : ContinuousOn H (Set.Icc y x) := fun t ht =>
        (hH t (hIcc ht)).continuousWithinAt.mono hIcc
      have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt H 0 t := fun t ht =>
        (hH t (hIcc (Set.Ioo_subset_Icc_self ht))).hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
            (Set.Subset.trans Set.Ioo_subset_Icc_self hIcc))
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ => (0 : ℝ)) hgt hcont hderiv
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hgt.ne'
      linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right hne]
  obtain ⟨x₀, hx₀⟩ := hI.2.nonempty
  exact ⟨H x₀, fun x hx => hsub x hx x₀ hx₀⟩

/-- Two primitives of the same function on a non-degenerate interval differ by a constant. -/
lemma exists_const_of_isPrimitiveOn {I : Set ℝ} (hI : IsNonDegenerateInterval I)
    {F₁ F₂ f : ℝ → ℝ} (hF₁ : IsPrimitiveOn I F₁ f) (hF₂ : IsPrimitiveOn I F₂ f) :
    ∃ C : ℝ, ∀ x ∈ I, F₂ x = F₁ x + C := by
  have hzero : IsPrimitiveOn I (fun x => F₂ x - F₁ x) (fun _ => 0) := by
    intro x hx
    have hsub := (hF₂ x hx).sub (hF₁ x hx)
    rw [sub_self] at hsub
    exact hsub
  obtain ⟨C, hC⟩ := eq_const_of_isPrimitiveOn_zero hI hzero
  refine ⟨C, fun x hx => ?_⟩
  linarith [hC x hx]

/-! ## Zone 4: Proposition 1 — Linearity of Primitives (Two Functions) -/

/-- **Proposition 1 (Part A)**: If `F` is a primitive of `f` and `G` is a primitive of `g`
on `I`, then `α F + β G` is a primitive of `α f + β g` on `I`. -/
theorem linearity_of_primitives_mem {I : Set ℝ} {F G f g : ℝ → ℝ}
    (hF : IsPrimitiveOn I F f) (hG : IsPrimitiveOn I G g) (α β : ℝ) :
    IsPrimitiveOn I (fun x => α * F x + β * G x) (fun x => α * f x + β * g x) :=
  isPrimitiveOn_add (isPrimitiveOn_const_mul hF α) (isPrimitiveOn_const_mul hG β)

/-- **Proposition 1 (Part B)**: On a non-degenerate interval `I`, when `(α, β) ≠ (0, 0)`,
the indefinite integral of `α f + β g` equals the Minkowski linear combination
`α ∫ f + β ∫ g` (modulo equality on `I`). -/
theorem linearity_of_primitives_eq {I : Set ℝ} (hI : IsNonDegenerateInterval I)
    {F₀ G₀ f g : ℝ → ℝ}
    (hF₀ : IsPrimitiveOn I F₀ f) (hG₀ : IsPrimitiveOn I G₀ g)
    {α β : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    IndefiniteIntegral I (fun x => α * f x + β * g x) = MinkowskiLinComb I α β f g := by
  ext H
  constructor
  · intro hH
    have hcomb := linearity_of_primitives_mem hF₀ hG₀ α β
    obtain ⟨C, hC⟩ := exists_const_of_isPrimitiveOn hI hcomb hH
    rcases hαβ with hα | hβ
    · refine ⟨fun x => F₀ x + C / α, isPrimitiveOn_add_const hF₀ (C / α), G₀, hG₀, ?_⟩
      intro x hx
      have hxC := hC x hx
      field_simp [hα]
      linarith
    · refine ⟨F₀, hF₀, fun x => G₀ x + C / β, isPrimitiveOn_add_const hG₀ (C / β), ?_⟩
      intro x hx
      have hxC := hC x hx
      field_simp [hβ]
      linarith
  · rintro ⟨F, hF, G, hG, hEq⟩
    have hcomb := linearity_of_primitives_mem hF hG α β
    intro x hx
    exact (hcomb x hx).congr (fun y hy => hEq y hy) (hEq x hx)

/-! ## Zone 5: Proposition 2 — Finite Sum Extension -/

/-- **Proposition 2**: Finite linear combination of primitives is a primitive of the
finite linear combination of the integrands. -/
theorem linearity_of_primitives_finset {ι : Type*} (s : Finset ι)
    {I : Set ℝ} (c : ι → ℝ) (F f : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IsPrimitiveOn I (F i) (f i)) :
    IsPrimitiveOn I (fun x => ∑ i ∈ s, c i * F i x) (fun x => ∑ i ∈ s, c i * f i x) := by
  intro x hx
  exact HasDerivWithinAt.fun_sum fun i hi => (hF i hi x hx).const_mul (c i)

/-! ## Zone 6: Non-Vacuity Witness -/

/-- Concrete witness on `Set.Icc 0 1`: `x ↦ 2 * x + 3 * x^2` is a primitive of
`x ↦ 2 * 1 + 3 * (2 * x)`, and `(2, 3) ≠ (0, 0)`. -/
theorem nonvacuity_witness :
    IsNonDegenerateInterval (Set.Icc (0 : ℝ) 1) ∧
    IsPrimitiveOn (Set.Icc (0 : ℝ) 1) (fun x => 2 * x + 3 * x ^ 2)
      (fun x => 2 * 1 + 3 * (2 * x)) := by
  refine ⟨⟨Set.ordConnected_Icc, ?_⟩, ?_⟩
  · exact ⟨0, Set.left_mem_Icc.mpr (by norm_num),
           1, Set.right_mem_Icc.mpr (by norm_num), by norm_num⟩
  · have hF : IsPrimitiveOn (Set.Icc (0 : ℝ) 1) (fun x => x) (fun _ => 1) :=
      fun x _ => hasDerivWithinAt_id x _
    have hG : IsPrimitiveOn (Set.Icc (0 : ℝ) 1) (fun x => x ^ 2) (fun x => 2 * x) := by
      intro x _
      have h := (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      simpa using h
    exact linearity_of_primitives_mem hF hG 2 3

/-! ## Zone 7: Axiom Audit -/

#print axioms linearity_of_primitives_mem
#print axioms linearity_of_primitives_eq
#print axioms linearity_of_primitives_finset
#print axioms nonvacuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.LinearityOfPrimitives
