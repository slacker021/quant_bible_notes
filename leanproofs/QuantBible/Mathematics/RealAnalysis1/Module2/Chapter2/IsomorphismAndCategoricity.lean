-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Theorem: Isomorphism and Categoricity of Complete Linearly Ordered Fields
# Markdown Proof: [[Proof of Isomorphism and Categoricity in the Real Numbers]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field R]`, `[ConditionallyCompleteLinearOrder R]`,
  `[IsStrictOrderedRing R]` (and for `R'`), encoding complete linearly ordered fields.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes that every conditionally complete linearly ordered field is Archimedean.
-/
private lemma archimedean_of_conditionally_complete
    {F : Type*} [Field F] [ConditionallyCompleteLinearOrder F] [IsStrictOrderedRing F] :
    Archimedean F := by
  rw [archimedean_iff_nat_lt]
  intro x
  by_contra h_not
  push Not at h_not
  let N : Set F := Set.range (fun n : ℕ => (n : F))
  have hN_nonempty : N.Nonempty := ⟨0, 0, by simp⟩
  have hN_bdd : BddAbove N := by
    refine ⟨x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact h_not n
  have h_lub : IsLUB N (sSup N) := isLUB_csSup hN_nonempty hN_bdd
  have h_lt : sSup N - 1 < sSup N := sub_lt_self (sSup N) zero_lt_one
  have h_not_ub : sSup N - 1 ∉ upperBounds N := fun h_ub => not_le_of_gt h_lt (h_lub.2 h_ub)
  simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at h_not_ub
  obtain ⟨_, ⟨n, rfl⟩, hn_gt⟩ := h_not_ub
  have h_succ_mem : ((n + 1 : ℕ) : F) ∈ N := ⟨n + 1, rfl⟩
  have h_succ_le : ((n + 1 : ℕ) : F) ≤ sSup N := h_lub.1 h_succ_mem
  push_cast at h_succ_le
  linarith

/--
Shows that for any element `x` in an Archimedean conditionally complete linearly ordered field,
the set of rational lower bounds `L_x` has a rational upper bound and is non-empty.
-/
private lemma rat_lower_bounds_nonempty_and_bdd
    {R R' : Type*}
    [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R]
    [Field R'] [ConditionallyCompleteLinearOrder R'] [IsStrictOrderedRing R']
    (x : R) :
    ({ y : R' | ∃ q : ℚ, (q : R) ≤ x ∧ (q : R') = y }).Nonempty ∧
    BddAbove ({ y : R' | ∃ q : ℚ, (q : R) ≤ x ∧ (q : R') = y }) := by
  have : Archimedean R := archimedean_of_conditionally_complete
  constructor
  · obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    refine ⟨((-(n : ℤ) : ℚ) : R'), -(n : ℤ), ?_, rfl⟩
    have h_le : ((-(n : ℤ) : ℚ) : R) ≤ x := by
      push_cast
      linarith
    exact h_le
  · obtain ⟨m, hm⟩ := exists_nat_gt x
    refine ⟨((m : ℚ) : R'), ?_⟩
    rintro y ⟨q, hqx, rfl⟩
    have hq_lt_m : (q : R) < ((m : ℚ) : R) := by
      have : (q : R) ≤ x := hqx
      have hm' : x < ((m : ℚ) : R) := by simpa using hm
      exact lt_of_le_of_lt this hm'
    have hq_lt_q : q < (m : ℚ) := Rat.cast_lt.mp hq_lt_m
    exact le_of_lt (Rat.cast_lt.mpr hq_lt_q)

/--
Verifies that any additive, multiplicative, order-preserving bijection between linearly
ordered fields fixes the canonical rational embedding.
-/
private lemma order_field_iso_fixes_rat
    {R R' : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    (g : R → R')
    (h_bij : Function.Bijective g)
    (h_add : ∀ x y : R, g (x + y) = g x + g y)
    (h_mul : ∀ x y : R, g (x * y) = g x * g y)
    (q : ℚ) :
    g (q : R) = (q : R') := by
  have h0 : g 0 = 0 := by
    have h := h_add 0 0
    rw [add_zero] at h
    linarith
  have h1 : g 1 = 1 := by
    have h_sq : g 1 * g 1 = g 1 := by
      rw [← h_mul 1 1, mul_one]
    have h_ne0 : g 1 ≠ 0 := by
      intro h_eq
      rw [← h0] at h_eq
      exact one_ne_zero (h_bij.1 h_eq)
    exact mul_left_cancel₀ h_ne0 (by rw [h_sq, mul_one])
  have h_nat : ∀ n : ℕ, g (n : R) = (n : R') := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      push_cast
      rw [h_add, ih, h1]
  have h_neg : ∀ x : R, g (-x) = -g x := by
    intro x
    have h := h_add x (-x)
    rw [add_neg_cancel, h0] at h
    linarith
  have h_int : ∀ m : ℤ, g (m : R) = (m : R') := by
    intro m
    cases m with
    | ofNat n => simpa using h_nat n
    | negSucc n =>
      have h_eq_R : (Int.negSucc n : R) = -((n + 1 : ℕ) : R) := by push_cast; ring
      have h_eq_R' : (Int.negSucc n : R') = -((n + 1 : ℕ) : R') := by push_cast; ring
      rw [h_eq_R, h_eq_R', h_neg, h_nat]
  have h_inv : ∀ x : R, x ≠ 0 → g x⁻¹ = (g x)⁻¹ := by
    intro x hx
    have h_prod : g x * g x⁻¹ = 1 := by
      rw [← h_mul, mul_inv_cancel₀ hx, h1]
    have h_gx_ne : g x ≠ 0 := by
      intro h_eq
      rw [← h0] at h_eq
      exact hx (h_bij.1 h_eq)
    exact eq_inv_of_mul_eq_one_right h_prod
  rw [Rat.cast_def, Rat.cast_def, div_eq_mul_inv, div_eq_mul_inv, h_mul, h_int]
  have h_den_ne : ((q.den : ℕ) : R) ≠ 0 := by exact_mod_cast q.den_nz
  rw [h_inv _ h_den_ne, h_nat]

/--
Verifies that the supremum-extension map `x ↦ sSup { (q : R') | (q : R) ≤ x }` preserves
products of strictly positive elements.
-/
private lemma rat_sup_map_mul_pos
    {R R' : Type*}
    [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R]
    [Field R'] [ConditionallyCompleteLinearOrder R'] [IsStrictOrderedRing R']
    (x y : R)
    (hx : 0 < x)
    (hy : 0 < y) :
    sSup { z : R' | ∃ q : ℚ, (q : R) ≤ x * y ∧ (q : R') = z } =
      sSup { z : R' | ∃ q : ℚ, (q : R) ≤ x ∧ (q : R') = z } *
      sSup { z : R' | ∃ q : ℚ, (q : R) ≤ y ∧ (q : R') = z } := by
  have : Archimedean R := archimedean_of_conditionally_complete
  have : Archimedean R' := archimedean_of_conditionally_complete
  let imgL : R → Set R' := fun t => { z : R' | ∃ q : ℚ, (q : R) ≤ t ∧ (q : R') = z }
  let f : R → R' := fun t => sSup (imgL t)
  have h_imgL_lub : ∀ t : R, IsLUB (imgL t) (f t) := fun t =>
    isLUB_csSup (rat_lower_bounds_nonempty_and_bdd t).1 (rat_lower_bounds_nonempty_and_bdd t).2
  have h_rat_le_f : ∀ (q : ℚ) (t : R), (q : R) ≤ t → (q : R') ≤ f t := fun q t hqt =>
    (h_imgL_lub t).1 ⟨q, hqt, rfl⟩
  have h_f_le_rat : ∀ (t : R) (q : ℚ), t ≤ (q : R) → f t ≤ (q : R') := by
    intro t q htq
    apply (h_imgL_lub t).2
    rintro z ⟨r, hrt, rfl⟩
    exact Rat.cast_le.mpr (Rat.cast_le.mp (le_trans hrt htq))
  have hfx_pos : 0 < f x := by
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hx
    have hq_pos' : (0 : R') < (q : R') := by
      have : (0 : ℚ) < q := by exact_mod_cast hq_lo
      exact_mod_cast this
    exact lt_of_lt_of_le hq_pos' (h_rat_le_f q x (le_of_lt hq_hi))
  have hfy_pos : 0 < f y := by
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hy
    have hq_pos' : (0 : R') < (q : R') := by
      have : (0 : ℚ) < q := by exact_mod_cast hq_lo
      exact_mod_cast this
    exact lt_of_lt_of_le hq_pos' (h_rat_le_f q y (le_of_lt hq_hi))
  change f (x * y) = f x * f y
  apply le_antisymm
  · by_contra h_not
    have h_lt : f x * f y < f (x * y) := not_le.mp h_not
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn h_lt
    have hq_lt_xy : (q : R) < x * y := by
      by_contra h_ge
      exact not_lt_of_ge (h_f_le_rat (x * y) q (not_lt.mp h_ge)) hq_hi
    have h_exists_ab : ∃ a b : ℚ, 0 < (a : R) ∧ (a : R) ≤ x ∧ 0 < (b : R) ∧ (b : R) ≤ y ∧
        (q : R) < ((a * b : ℚ) : R) := by
      by_cases hq_pos : 0 < (q : R)
      · have h_qy_lt_x : (q : R) / y < x := (div_lt_iff₀ hy).mpr hq_lt_xy
        obtain ⟨a, ha_lo, ha_hi⟩ := exists_rat_btwn h_qy_lt_x
        have ha_pos : 0 < (a : R) := lt_trans (div_pos hq_pos hy) ha_lo
        have h_qa_lt_y : (q : R) / (a : R) < y := by
          rw [div_lt_iff₀ ha_pos]
          have := (div_lt_iff₀ hy).mp ha_lo
          linarith
        obtain ⟨b, hb_lo, hb_hi⟩ := exists_rat_btwn h_qa_lt_y
        have hb_pos : 0 < (b : R) := lt_trans (div_pos hq_pos ha_pos) hb_lo
        refine ⟨a, b, ha_pos, le_of_lt ha_hi, hb_pos, le_of_lt hb_hi, ?_⟩
        push_cast
        have := (div_lt_iff₀ ha_pos).mp hb_lo
        linarith
      · obtain ⟨a, ha_lo, ha_hi⟩ := exists_rat_btwn hx
        obtain ⟨b, hb_lo, hb_hi⟩ := exists_rat_btwn hy
        refine ⟨a, b, ha_lo, le_of_lt ha_hi, hb_lo, le_of_lt hb_hi, ?_⟩
        push_cast
        have hab_pos : 0 < (a : R) * (b : R) := mul_pos ha_lo hb_lo
        linarith
    obtain ⟨a, b, _, hax, hb_pos, hby, hq_lt_ab⟩ := h_exists_ab
    have hq_lt_ab' : (q : R') < (a : R') * (b : R') := by
      have h1 : q < a * b := Rat.cast_lt.mp hq_lt_ab
      have h2 : (q : R') < ((a * b : ℚ) : R') := Rat.cast_lt.mpr h1
      simpa using h2
    have ha_le : (a : R') ≤ f x := h_rat_le_f a x hax
    have hb_le : (b : R') ≤ f y := h_rat_le_f b y hby
    have h_prod_le : (a : R') * (b : R') ≤ f x * f y :=
      mul_le_mul ha_le hb_le (le_of_lt (by
        have : (0 : ℚ) < b := by exact_mod_cast hb_pos
        exact_mod_cast this)) (le_of_lt hfx_pos)
    linarith
  · by_contra h_not
    have h_lt : f (x * y) < f x * f y := not_le.mp h_not
    have h_div_lt : f (x * y) / f y < f x := (div_lt_iff₀ hfy_pos).mpr h_lt
    have h_bound_lt_fx : max 0 (f (x * y) / f y) < f x := max_lt hfx_pos h_div_lt
    obtain ⟨a', ⟨a, hax, rfl⟩, ha_gt⟩ : ∃ a' ∈ imgL x, max 0 (f (x * y) / f y) < a' := by
      by_contra h_all
      push Not at h_all
      have h_le : f x ≤ max 0 (f (x * y) / f y) := (h_imgL_lub x).2 h_all
      exact not_lt_of_ge h_le h_bound_lt_fx
    have ha_pos' : 0 < (a : R') := lt_of_le_of_lt (le_max_left _ _) ha_gt
    have ha_gt_div : f (x * y) / f y < (a : R') := lt_of_le_of_lt (le_max_right _ _) ha_gt
    have h_div2_lt : f (x * y) / (a : R') < f y := by
      rw [div_lt_iff₀ ha_pos']
      have := (div_lt_iff₀ hfy_pos).mp ha_gt_div
      linarith
    have h_bound_lt_fy : max 0 (f (x * y) / (a : R')) < f y := max_lt hfy_pos h_div2_lt
    obtain ⟨b', ⟨b, hby, rfl⟩, hb_gt⟩ : ∃ b' ∈ imgL y, max 0 (f (x * y) / (a : R')) < b' := by
      by_contra h_all
      push Not at h_all
      have h_le : f y ≤ max 0 (f (x * y) / (a : R')) := (h_imgL_lub y).2 h_all
      exact not_lt_of_ge h_le h_bound_lt_fy
    have hb_pos' : 0 < (b : R') := lt_of_le_of_lt (le_max_left _ _) hb_gt
    have hb_gt_div : f (x * y) / (a : R') < (b : R') := lt_of_le_of_lt (le_max_right _ _) hb_gt
    have hb_pos : 0 < (b : R) := by
      have : (0 : ℚ) < b := by exact_mod_cast hb_pos'
      exact_mod_cast this
    have hab_le_xy : ((a * b : ℚ) : R) ≤ x * y := by
      push_cast
      exact mul_le_mul hax hby (le_of_lt hb_pos) (le_of_lt hx)
    have hab_le_f : (a : R') * (b : R') ≤ f (x * y) := by
      have := h_rat_le_f (a * b) (x * y) hab_le_xy
      simpa using this
    have h_f_lt_ab : f (x * y) < (a : R') * (b : R') := by
      have := (div_lt_iff₀ ha_pos').mp hb_gt_div
      linarith
    linarith

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes categoricity of the real numbers: between any two conditionally complete
linearly ordered fields `R` and `R'`, there exists a unique order-preserving field
isomorphism `f : R → R'`.
-/
theorem complete_ordered_field_categoricity
    {R R' : Type*}
    [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R]
    [Field R'] [ConditionallyCompleteLinearOrder R'] [IsStrictOrderedRing R'] :
    ∃! f : R → R',
      Function.Bijective f ∧
      (∀ x y : R, f (x + y) = f x + f y) ∧
      (∀ x y : R, f (x * y) = f x * f y) ∧
      (∀ x y : R, x ≤ y ↔ f x ≤ f y) := by
  have : Archimedean R := archimedean_of_conditionally_complete
  have : Archimedean R' := archimedean_of_conditionally_complete
  -- Milestone 1: Construct `f : R → R'` via `f(x) = sSup { (q : R') | (q : R) ≤ x }`.
  let imgL : R → Set R' := fun x => { y : R' | ∃ q : ℚ, (q : R) ≤ x ∧ (q : R') = y }
  let f : R → R' := fun x => sSup (imgL x)
  have h_imgL_lub : ∀ x : R, IsLUB (imgL x) (f x) := fun x =>
    isLUB_csSup (rat_lower_bounds_nonempty_and_bdd x).1 (rat_lower_bounds_nonempty_and_bdd x).2
  have h_f_rat : ∀ q : ℚ, f (q : R) = (q : R') := by
    intro q
    apply le_antisymm
    · apply (h_imgL_lub (q : R)).2
      rintro y ⟨r, hrq, rfl⟩
      exact Rat.cast_le.mpr (Rat.cast_le.mp hrq)
    · exact (h_imgL_lub (q : R)).1 ⟨q, le_rfl, rfl⟩
  have h_rat_le_f : ∀ (q : ℚ) (x : R), (q : R) ≤ x → (q : R') ≤ f x := by
    intro q x hqx
    exact (h_imgL_lub x).1 ⟨q, hqx, rfl⟩
  have h_f_le_rat : ∀ (x : R) (q : ℚ), x ≤ (q : R) → f x ≤ (q : R') := by
    intro x q hxq
    apply (h_imgL_lub x).2
    rintro y ⟨r, hrx, rfl⟩
    exact Rat.cast_le.mpr (Rat.cast_le.mp (le_trans hrx hxq))
  -- Milestone 2: Establish strict monotonicity (hence injectivity) of `f`.
  have h_strict_mono : StrictMono f := by
    intro x y hxy
    obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_rat_btwn hxy
    obtain ⟨r₂, hr₂_lo, hr₂_hi⟩ := exists_rat_btwn hr₁_hi
    have h1 : f x ≤ (r₁ : R') := h_f_le_rat x r₁ (le_of_lt hr₁_lo)
    have h2 : (r₁ : R') < (r₂ : R') := Rat.cast_lt.mpr (Rat.cast_lt.mp hr₂_lo)
    have h3 : (r₂ : R') ≤ f y := h_rat_le_f r₂ y (le_of_lt hr₂_hi)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have h_order : ∀ x y : R, x ≤ y ↔ f x ≤ f y := fun x y => h_strict_mono.le_iff_le.symm
  -- Milestone 3: Establish surjectivity of `f` using `S = { (q : R) | (q : R') ≤ y' }`.
  have h_surj : Function.Surjective f := by
    intro y'
    let S : Set R := { z : R | ∃ q : ℚ, (q : R') ≤ y' ∧ (q : R) = z }
    have hS_ne : S.Nonempty := (rat_lower_bounds_nonempty_and_bdd (R := R') (R' := R) y').1
    have hS_bdd : BddAbove S := (rat_lower_bounds_nonempty_and_bdd (R := R') (R' := R) y').2
    let x : R := sSup S
    have hS_lub : IsLUB S x := isLUB_csSup hS_ne hS_bdd
    refine ⟨x, ?_⟩
    by_contra h_ne
    rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
    · obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn h_lt
      have hq_mem : (q : R) ∈ S := ⟨q, le_of_lt hq_hi, rfl⟩
      have hq_le_x : (q : R) ≤ x := hS_lub.1 hq_mem
      have hq_le_fx : (q : R') ≤ f x := h_rat_le_f q x hq_le_x
      exact not_lt_of_ge hq_le_fx hq_lo
    · obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn h_gt
      have hx_le_q : x ≤ (q : R) := by
        apply hS_lub.2
        rintro z ⟨s, hsy, rfl⟩
        exact Rat.cast_le.mpr (Rat.cast_le.mp (le_of_lt (lt_of_le_of_lt hsy hq_lo)))
      have hfx_le_q : f x ≤ (q : R') := h_f_le_rat x q hx_le_q
      exact not_lt_of_ge hfx_le_q hq_hi
  -- Milestone 4: Prove additivity `f (x + y) = f x + f y`.
  have h_add : ∀ x y : R, f (x + y) = f x + f y := by
    intro x y
    apply le_antisymm
    · by_contra h_not
      have h_lt : f x + f y < f (x + y) := not_le.mp h_not
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn h_lt
      have hq_lt_xy : (q : R) < x + y := by
        by_contra h_ge
        have h_le : f (x + y) ≤ (q : R') := h_f_le_rat (x + y) q (not_lt.mp h_ge)
        exact not_lt_of_ge h_le hq_hi
      set δ : R := (x + y - (q : R)) / 2 with hδ_def
      have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
      obtain ⟨a, ha_lo, ha_hi⟩ := exists_rat_btwn (sub_lt_self x hδ_pos)
      obtain ⟨b, hb_lo, hb_hi⟩ := exists_rat_btwn (sub_lt_self y hδ_pos)
      have h_q_lt_ab : (q : R) < ((a + b : ℚ) : R) := by
        push_cast
        rw [hδ_def] at ha_lo hb_lo
        linarith
      have h_q_lt_ab' : (q : R') < (a : R') + (b : R') := by
        have h1 : q < a + b := Rat.cast_lt.mp h_q_lt_ab
        have h2 : (q : R') < ((a + b : ℚ) : R') := Rat.cast_lt.mpr h1
        simpa using h2
      have ha_le : (a : R') ≤ f x := h_rat_le_f a x (le_of_lt ha_hi)
      have hb_le : (b : R') ≤ f y := h_rat_le_f b y (le_of_lt hb_hi)
      linarith
    · by_contra h_not
      have h_lt : f (x + y) < f x + f y := not_le.mp h_not
      set ε : R' := (f x + f y - f (x + y)) / 2 with hε_def
      have hε_pos : 0 < ε := by rw [hε_def]; linarith
      obtain ⟨a', ⟨a, hax, rfl⟩, ha_gt⟩ : ∃ a' ∈ imgL x, f x - ε < a' := by
        by_contra h_all
        push Not at h_all
        have h_le : f x ≤ f x - ε := (h_imgL_lub x).2 h_all
        linarith
      obtain ⟨b', ⟨b, hby, rfl⟩, hb_gt⟩ : ∃ b' ∈ imgL y, f y - ε < b' := by
        by_contra h_all
        push Not at h_all
        have h_le : f y ≤ f y - ε := (h_imgL_lub y).2 h_all
        linarith
      have hab_le : ((a + b : ℚ) : R) ≤ x + y := by
        push_cast
        linarith
      have hab_le_f : ((a + b : ℚ) : R') ≤ f (x + y) := h_rat_le_f (a + b) (x + y) hab_le
      push_cast at hab_le_f
      rw [hε_def] at ha_gt hb_gt
      linarith
  have h_zero : f 0 = 0 := by
    have h := h_f_rat 0
    simpa using h
  have h_neg : ∀ x : R, f (-x) = -f x := by
    intro x
    have h := h_add x (-x)
    rw [add_neg_cancel, h_zero] at h
    linarith
  -- Milestone 5: Prove multiplicativity `f (x * y) = f x * f y` (positive case then all signs).
  have h_mul_pos : ∀ x y : R, 0 < x → 0 < y → f (x * y) = f x * f y :=
    fun x y hx hy => rat_sup_map_mul_pos x y hx hy
  have h_mul : ∀ x y : R, f (x * y) = f x * f y := by
    intro x y
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · have h := h_mul_pos (-x) (-y) (neg_pos.mpr hx_neg) (neg_pos.mpr hy_neg)
        rw [neg_mul_neg, h_neg, h_neg, neg_mul_neg] at h
        exact h
      · simp [h_zero]
      · have h := h_mul_pos (-x) y (neg_pos.mpr hx_neg) hy_pos
        rw [neg_mul, h_neg, h_neg, neg_mul] at h
        linarith
    · simp [h_zero]
    · rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · have h := h_mul_pos x (-y) hx_pos (neg_pos.mpr hy_neg)
        rw [mul_neg, h_neg, h_neg, mul_neg] at h
        linarith
      · simp [h_zero]
      · exact h_mul_pos x y hx_pos hy_pos
  -- Milestone 6: Establish uniqueness of the order-preserving field isomorphism.
  refine ⟨f, ⟨⟨h_strict_mono.injective, h_surj⟩, h_add, h_mul, h_order⟩, ?_⟩
  intro g ⟨hg_bij, hg_add, hg_mul, hg_order⟩
  funext x
  have hg_rat : ∀ q : ℚ, g (q : R) = (q : R') :=
    order_field_iso_fixes_rat g hg_bij hg_add hg_mul
  apply le_antisymm
  · by_contra h_not
    have h_lt : f x < g x := not_le.mp h_not
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn h_lt
    have hq_lt_x : (q : R) < x := by
      have h_le : (q : R) ≤ x := (hg_order (q : R) x).mpr (by rw [hg_rat]; exact le_of_lt hq_hi)
      by_contra h_not_lt
      have h_eq : (q : R) = x := le_antisymm h_le (not_lt.mp h_not_lt)
      rw [← h_eq, hg_rat] at hq_hi
      exact lt_irrefl _ hq_hi
    have hq_le_fx : (q : R') ≤ f x := h_rat_le_f q x (le_of_lt hq_lt_x)
    exact not_lt_of_ge hq_le_fx hq_lo
  · apply (h_imgL_lub x).2
    rintro y ⟨q, hqx, rfl⟩
    rw [← hg_rat q]
    exact (hg_order (q : R) x).mp hqx

-- Zone 6: Canonical Instantiation Witness

/--
Certifies that the typeclass premises of `complete_ordered_field_categoricity` are
satisfied by the real numbers `ℝ`.
-/
lemma complete_ordered_field_categoricity_real_witness :
    ∃! f : ℝ → ℝ,
      Function.Bijective f ∧
      (∀ x y : ℝ, f (x + y) = f x + f y) ∧
      (∀ x y : ℝ, f (x * y) = f x * f y) ∧
      (∀ x y : ℝ, x ≤ y ↔ f x ≤ f y) :=
  complete_ordered_field_categoricity

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.complete_ordered_field_categoricity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete_ordered_field_categoricity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.complete_ordered_field_categoricity_real_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete_ordered_field_categoricity_real_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
