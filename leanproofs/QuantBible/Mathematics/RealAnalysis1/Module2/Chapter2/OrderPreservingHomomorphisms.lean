-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Theorem: Properties of Order-Preserving Homomorphisms
# Markdown Proof: [[Proof of Properties of Order-Preserving Homomorphisms]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field R]`, `[LinearOrder R]`,
  `[IsStrictOrderedRing R]` (and for `R'`), encoding linearly ordered fields.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes preservation of `0`, `1`, and additive inverses for any non-trivial
ring homomorphism `f : R → R'` between linearly ordered fields.
-/
theorem order_hom_preserves_identities
    {R R' : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    (f : R → R')
    (h_nontriv : ∃ x₀ : R, f x₀ ≠ 0)
    (h_add : ∀ x y : R, f (x + y) = f x + f y)
    (h_mul : ∀ x y : R, f (x * y) = f x * f y) :
    f 0 = 0 ∧ f 1 = 1 ∧ ∀ x : R, f (-x) = -f x := by
  -- Milestone 1: Deduce `f 0 = 0` from `f (0 + 0) = f 0 + f 0`.
  have h0 : f 0 = 0 := by
    have h := h_add 0 0
    rw [add_zero] at h
    linarith
  -- Milestone 2: Deduce `f (-x) = -f x` from `f (x + (-x)) = f 0`.
  have h_neg : ∀ x : R, f (-x) = -f x := by
    intro x
    have h := h_add x (-x)
    rw [add_neg_cancel, h0] at h
    linarith
  -- Milestone 3: Deduce `f 1 = 1` from `f 1 * (f 1 - 1) = 0` and non-triviality.
  have h1 : f 1 = 1 := by
    have h_idem : f 1 * (f 1 - 1) = 0 := by
      have h := h_mul 1 1
      rw [mul_one] at h
      calc
        f 1 * (f 1 - 1) = f 1 * f 1 - f 1 := by ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp h_idem with h1_zero | h1_one
    · obtain ⟨x₀, hx₀⟩ := h_nontriv
      have h_all_zero : f x₀ = 0 := by
        calc
          f x₀ = f (x₀ * 1) := by rw [mul_one]
          _ = f x₀ * f 1 := h_mul x₀ 1
          _ = f x₀ * 0 := by rw [h1_zero]
          _ = 0 := mul_zero _
      exact False.elim (hx₀ h_all_zero)
    · linarith
  exact ⟨h0, h1, h_neg⟩

/--
Establishes that any non-trivial order-preserving ring homomorphism `f : R → R'`
between linearly ordered fields fixes the canonical rational embedding `ℚ ↪ R`,
and restricts to a strictly order-preserving, injective field isomorphism from
the rational subfield of `R` onto the rational subfield of `R'`.
-/
theorem order_hom_rat_restriction_isomorphism
    {R R' : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    (f : R → R')
    (h_nontriv : ∃ x₀ : R, f x₀ ≠ 0)
    (h_add : ∀ x y : R, f (x + y) = f x + f y)
    (h_mul : ∀ x y : R, f (x * y) = f x * f y)
    (h_mono : ∀ x y : R, x ≤ y → f x ≤ f y) :
    (∀ q : ℚ, f (q : R) = (q : R')) ∧
    (∀ r₁ r₂ : ℚ, r₁ < r₂ ↔ f (r₁ : R) < f (r₂ : R)) ∧
    (∀ r₁ r₂ : ℚ, f (r₁ : R) = f (r₂ : R) → r₁ = r₂) := by
  have _ := h_mono
  obtain ⟨h0, h1, h_neg⟩ := order_hom_preserves_identities f h_nontriv h_add h_mul
  -- Milestone 1: Verify `f (n : R) = (n : R')` for all `n : ℕ` by induction.
  have h_nat : ∀ n : ℕ, f (n : R) = (n : R') := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      push_cast
      rw [h_add, ih, h1]
  -- Milestone 2: Extend to `ℤ` via `f (-n) = -f n`.
  have h_int : ∀ m : ℤ, f (m : R) = (m : R') := by
    intro m
    cases m with
    | ofNat n => simpa using h_nat n
    | negSucc n =>
      have h_eq_R : (Int.negSucc n : R) = -((n + 1 : ℕ) : R) := by push_cast; ring
      have h_eq_R' : (Int.negSucc n : R') = -((n + 1 : ℕ) : R') := by push_cast; ring
      rw [h_eq_R, h_eq_R', h_neg, h_nat]
  -- Milestone 3: Extend to `ℚ` via `f (m / n) = f m * (f n)⁻¹`.
  have h_rat : ∀ q : ℚ, f (q : R) = (q : R') := by
    intro q
    have hn_ne_R : ((q.den : ℕ) : R) ≠ 0 := by exact_mod_cast q.den_nz
    have hn_ne_R' : ((q.den : ℕ) : R') ≠ 0 := by exact_mod_cast q.den_nz
    have h_eq_num : (q.num : R) = (q : R) * ((q.den : ℕ) : R) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hn_ne_R]
    have h_apply : (q.num : R') = f (q : R) * ((q.den : ℕ) : R') := by
      calc
        (q.num : R') = f (q.num : R) := (h_int q.num).symm
        _ = f ((q : R) * ((q.den : ℕ) : R)) := by rw [h_eq_num]
        _ = f (q : R) * f ((q.den : ℕ) : R) := h_mul _ _
        _ = f (q : R) * ((q.den : ℕ) : R') := by rw [h_nat]
    conv_rhs => rw [Rat.cast_def]
    exact (eq_div_iff hn_ne_R').mpr h_apply.symm
  -- Milestone 4: Deduce strict order preservation and injectivity on `ℚ`.
  have h_strict : ∀ r₁ r₂ : ℚ, r₁ < r₂ ↔ f (r₁ : R) < f (r₂ : R) := by
    intro r₁ r₂
    rw [h_rat r₁, h_rat r₂]
    exact Rat.cast_lt.symm
  have h_inj : ∀ r₁ r₂ : ℚ, f (r₁ : R) = f (r₂ : R) → r₁ = r₂ := by
    intro r₁ r₂ h_eq
    rw [h_rat r₁, h_rat r₂] at h_eq
    exact Rat.cast_injective h_eq
  exact ⟨h_rat, h_strict, h_inj⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `order_hom_rat_restriction_isomorphism` are jointly
satisfiable by the identity map `id : ℝ → ℝ`.
-/
lemma order_hom_rat_restriction_isomorphism_witness :
    ∃ f : ℝ → ℝ,
      (∃ x₀ : ℝ, f x₀ ≠ 0) ∧
      (∀ x y : ℝ, f (x + y) = f x + f y) ∧
      (∀ x y : ℝ, f (x * y) = f x * f y) ∧
      (∀ x y : ℝ, x ≤ y → f x ≤ f y) ∧
      (∃ a b : ℝ, f a ≠ f b) := by
  refine ⟨id, ⟨1, one_ne_zero⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h,
    ⟨0, 1, zero_ne_one⟩⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.order_hom_preserves_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_hom_preserves_identities

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.order_hom_rat_restriction_isomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_hom_rat_restriction_isomorphism

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.order_hom_rat_restriction_isomorphism_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_hom_rat_restriction_isomorphism_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
