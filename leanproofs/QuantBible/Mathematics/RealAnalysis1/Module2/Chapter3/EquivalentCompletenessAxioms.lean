-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 3 - The Completeness of the Real Numbers
# Target: Propositions 1–4: Equivalence of Completeness Axioms
# Markdown Proof: [[Proof that Different Axioms Can be Used]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: The Markdown text writes `ℝ` as the ambient ordered field and
  states in Proposition 4 that all five completeness formulations are mutually equivalent
  over an ordered field. Accordingly, the formalization quantifies over an arbitrary linearly
  ordered field `{F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]` so that the
  completeness axioms are genuinely non-trivial hypotheses rather than already-satisfied
  properties of `ℝ`. Additional Lean-only technical typeclasses: `[Field F]`,
  `[LinearOrder F]`, `[IsStrictOrderedRing F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
States the Least Upper Bound Principle over a linearly ordered field `F`: every non-empty
subset of `F` that is bounded from above possesses a least upper bound in `F`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7).
-/
def LeastUpperBoundProp (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ X : Set F, X.Nonempty → BddAbove X → ∃ s : F, IsLUB X s

/--
States the Greatest Lower Bound Principle over a linearly ordered field `F`: every non-empty
subset of `F` that is bounded from below possesses a greatest lower bound in `F`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7).
-/
def GreatestLowerBoundProp (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ X : Set F, X.Nonempty → BddBelow X → ∃ i : F, IsGLB X i

/--
States the Chapter 1 Axiom of Completeness over a linearly ordered field `F`: for any two
non-empty subsets `X` and `Y` of `F` satisfying `x ≤ y` for all `x ∈ X` and `y ∈ Y`, there
exists a separating element `c ∈ F` with `x ≤ c ≤ y` for all `x ∈ X` and `y ∈ Y`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7).
-/
def OrderCompletenessProp (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ X Y : Set F, X.Nonempty → Y.Nonempty → (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) →
    ∃ c : F, (∀ x ∈ X, x ≤ c) ∧ (∀ y ∈ Y, c ≤ y)

/--
States the Principle of Archimedes over a linearly ordered field `F`: for every element
`x ∈ F`, there exists a natural number `n : ℕ` strictly exceeding `x`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7).
-/
def ArchimedesProp (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ x : F, ∃ n : ℕ, x < (n : F)

/--
States the Cauchy-Cantor Nested Intervals Principle over a linearly ordered field `F`: every
nested sequence of closed intervals `[a n, b n]` has a non-empty intersection in `F`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7).
-/
def CauchyCantorProp (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ (a b : ℕ → F),
    (∀ n : ℕ, a n ≤ b n) →
    (∀ n : ℕ, a n ≤ a (n + 1)) →
    (∀ n : ℕ, b (n + 1) ≤ b n) →
    ∃ c : F, ∀ n : ℕ, a n ≤ c ∧ c ≤ b n

/--
Defines a limit point `c ∈ F` of a subset `A ⊆ F`: every open symmetric neighborhood
`(c - ε, c + ε)` (`ε > 0`) contains infinitely many elements of `A`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7).
-/
def IsLimitPoint (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c : F) (A : Set F) : Prop :=
  ∀ ε : F, 0 < ε → (A ∩ Set.Ioo (c - ε) (c + ε)).Infinite

/--
States the Bolzano-Weierstrass Principle over a linearly ordered field `F`: every bounded
infinite subset of `F` possesses at least one limit point in `F`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7).
-/
def BolzanoWeierstrassProp (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ A : Set F, A.Infinite → BddBelow A → BddAbove A → ∃ c : F, IsLimitPoint F c A

/--
States the Borel-Lebesgue Finite Covering Principle over a linearly ordered field `F`: every
cover of a closed bounded interval `[a, b]` by open intervals admits a finite subcover.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7).
-/
def BorelLebesgueProp (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ (a b : F) (ι : Type u) (u v : ι → F),
    a ≤ b →
    (Set.Icc a b ⊆ ⋃ i : ι, Set.Ioo (u i) (v i)) →
    ∃ s : Finset ι, Set.Icc a b ⊆ ⋃ i ∈ s, Set.Ioo (u i) (v i)

/--
Verifies that `ArchimedesProp` reduces to Mathlib's `Archimedean` typeclass over any
linearly ordered field.
-/
lemma archimedesProp_iff_archimedean
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ArchimedesProp F ↔ Archimedean F := by
  constructor
  · intro h_arch
    refine ⟨fun x y hy => ?_⟩
    obtain ⟨n, hn⟩ := h_arch (x / y)
    refine ⟨n, ?_⟩
    rw [nsmul_eq_mul]
    exact le_of_lt ((div_lt_iff₀ hy).mp hn)
  · intro h_arch x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn⟩

section Proposition1

-- Zone 4: Private Algebraic Helper Lemmas for Proposition 1

/--
Recursive bisection step used in Proposition 1: given an interval `(a, b)` and an upper-bound
predicate `P`, bisects at the midpoint `m = (a + b) / 2` and keeps the left half `[a, m]` if
`P m` holds, or the right half `[m, b]` otherwise.
-/
private noncomputable def bisectInterval
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (P : F → Prop) (a₀ b₀ : F) : ℕ → F × F
  | 0 => (a₀, b₀)
  | n + 1 =>
    let ab := bisectInterval P a₀ b₀ n
    let m := (ab.1 + ab.2) / 2
    by
      classical
      exact if P m then (ab.1, m) else (m, ab.2)

/--
Maintains the endpoint invariants of `bisectInterval`: the left endpoint never satisfies `P`,
while the right endpoint always satisfies `P`.
-/
private lemma bisectInterval_invariant
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (P : F → Prop) (a₀ b₀ : F) (ha₀ : ¬ P a₀) (hb₀ : P b₀) :
    ∀ n : ℕ, ¬ P (bisectInterval P a₀ b₀ n).1 ∧ P (bisectInterval P a₀ b₀ n).2
  | 0 => ⟨ha₀, hb₀⟩
  | n + 1 => by
    have ih := bisectInterval_invariant P a₀ b₀ ha₀ hb₀ n
    dsimp [bisectInterval]
    split_ifs with hm
    · exact ⟨ih.1, hm⟩
    · exact ⟨hm, ih.2⟩

/--
Computes the exact length of the `n`-th bisection interval:
`b_n - a_n = (b₀ - a₀) / 2 ^ n`.
-/
private lemma bisectInterval_length
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (P : F → Prop) (a₀ b₀ : F) :
    ∀ n : ℕ,
      (bisectInterval P a₀ b₀ n).2 - (bisectInterval P a₀ b₀ n).1 =
        (b₀ - a₀) / (2 : F) ^ n
  | 0 => by simp [bisectInterval]
  | n + 1 => by
    have ih := bisectInterval_length P a₀ b₀ n
    classical
    dsimp [bisectInterval]
    split_ifs
    · calc
        ((bisectInterval P a₀ b₀ n).1 + (bisectInterval P a₀ b₀ n).2) / 2 -
            (bisectInterval P a₀ b₀ n).1
          = ((bisectInterval P a₀ b₀ n).2 - (bisectInterval P a₀ b₀ n).1) / 2 := by ring
        _ = ((b₀ - a₀) / (2 : F) ^ n) / 2 := by rw [ih]
        _ = (b₀ - a₀) / (2 : F) ^ (n + 1) := by
            rw [pow_succ]
            field_simp
    · calc
        (bisectInterval P a₀ b₀ n).2 -
            ((bisectInterval P a₀ b₀ n).1 + (bisectInterval P a₀ b₀ n).2) / 2
          = ((bisectInterval P a₀ b₀ n).2 - (bisectInterval P a₀ b₀ n).1) / 2 := by ring
        _ = ((b₀ - a₀) / (2 : F) ^ n) / 2 := by rw [ih]
        _ = (b₀ - a₀) / (2 : F) ^ (n + 1) := by
            rw [pow_succ]
            field_simp

/--
Establishes Bernoulli's inequality for base `2` in any linearly ordered field:
`1 + n ≤ 2 ^ n` for all `n : ℕ`.
-/
private lemma two_pow_ge_one_add_nat
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n : ℕ) : (1 : F) + (n : F) ≤ (2 : F) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk_nonneg : (0 : F) ≤ (k : F) := Nat.cast_nonneg k
    calc
      (1 : F) + ((k + 1 : ℕ) : F) = (1 : F) + ((k : F) + 1) := by push_cast; rfl
      _ ≤ 2 * (1 + (k : F)) := by linarith
      _ ≤ 2 * (2 : F) ^ k := by linarith
      _ = (2 : F) ^ (k + 1) := by rw [pow_succ']

-- Zone 5: Primary Target Theorem (Proposition 1)

/--
Establishes Proposition 1: in any linearly ordered field `F`, the Cauchy-Cantor Nested
Intervals Principle together with the Principle of Archimedes implies the Least Upper Bound
Principle.
-/
theorem cauchy_cantor_archimedes_implies_lub
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_cc : CauchyCantorProp F)
    (h_arch : ArchimedesProp F) :
    LeastUpperBoundProp F := by
  intro X h_ne h_bdd
  classical
  -- Milestone 1: Handle the case where `X` possesses a maximum element.
  by_cases h_max : ∃ m ∈ X, m ∈ upperBounds X
  · obtain ⟨m, hm_X, hm_ub⟩ := h_max
    refine ⟨m, hm_ub, ?_⟩
    intro y hy
    exact hy hm_X
  · -- Milestone 2: Select `a₀ ∈ X` (not an upper bound) and `b₀ ∈ upperBounds X`.
    obtain ⟨a₀, ha₀_X⟩ := h_ne
    obtain ⟨b₀, hb₀_ub⟩ := h_bdd
    have ha₀_not_ub : a₀ ∉ upperBounds X := fun h => h_max ⟨a₀, ha₀_X, h⟩
    let a : ℕ → F := fun n => (bisectInterval (fun x => x ∈ upperBounds X) a₀ b₀ n).1
    let b : ℕ → F := fun n => (bisectInterval (fun x => x ∈ upperBounds X) a₀ b₀ n).2
    have h_inv : ∀ n : ℕ, a n ∉ upperBounds X ∧ b n ∈ upperBounds X :=
      bisectInterval_invariant (fun x => x ∈ upperBounds X) a₀ b₀ ha₀_not_ub hb₀_ub
    -- Milestone 3: Verify nestedness of `[a n, b n]`.
    have h_ab : ∀ n : ℕ, a n ≤ b n := by
      intro n
      have ha_not : a n ∉ upperBounds X := (h_inv n).1
      have hb_ub : b n ∈ upperBounds X := (h_inv n).2
      have h_ex : ∃ x ∈ X, a n < x := by
        by_contra h_all
        apply ha_not
        intro x hx
        by_contra h_gt
        exact h_all ⟨x, hx, lt_of_not_ge h_gt⟩
      obtain ⟨x, hx_X, hax⟩ := h_ex
      exact le_of_lt (lt_of_lt_of_le hax (hb_ub hx_X))
    have h_a_mono : ∀ n : ℕ, a n ≤ a (n + 1) := by
      intro n
      have hab_n : a n ≤ b n := h_ab n
      dsimp [a, bisectInterval]
      split_ifs <;> linarith
    have h_b_mono : ∀ n : ℕ, b (n + 1) ≤ b n := by
      intro n
      have hab_n : a n ≤ b n := h_ab n
      dsimp [b, bisectInterval]
      split_ifs <;> linarith
    -- Milestone 4: Show that the interval lengths shrink below any `ε > 0`.
    have ha₀_lt_b₀ : a₀ < b₀ := by
      have h_ex : ∃ x ∈ X, a₀ < x := by
        by_contra h_all
        apply ha₀_not_ub
        intro x hx
        by_contra h_gt
        exact h_all ⟨x, hx, lt_of_not_ge h_gt⟩
      obtain ⟨x, hx_X, hax⟩ := h_ex
      exact lt_of_lt_of_le hax (hb₀_ub hx_X)
    have h_len_shrink : ∀ ε : F, 0 < ε → ∃ n : ℕ, b n - a n < ε := by
      intro ε hε
      obtain ⟨n, hn⟩ := h_arch ((b₀ - a₀) / ε)
      have h_diff_pos : 0 < b₀ - a₀ := sub_pos.mpr ha₀_lt_b₀
      have h_div_pos : 0 < (b₀ - a₀) / ε := div_pos h_diff_pos hε
      have hn_pos : (0 : F) < (n : F) := lt_trans h_div_pos hn
      have h_bernoulli : (n : F) < (2 : F) ^ n := by
        have h1 := two_pow_ge_one_add_nat (F := F) n
        linarith
      have h_n_lt : b₀ - a₀ < (n : F) * ε := (div_lt_iff₀ hε).mp hn
      have h_pow_pos : (0 : F) < (2 : F) ^ n := by positivity
      refine ⟨n, ?_⟩
      rw [bisectInterval_length]
      rw [div_lt_iff₀ h_pow_pos]
      have h_prod : (n : F) * ε < ε * (2 : F) ^ n := by
        nlinarith
      exact lt_trans h_n_lt h_prod
    -- Milestone 5: Invoke Cauchy-Cantor to obtain `c ∈ ⋂ n, [a n, b n]`.
    obtain ⟨c, hc⟩ := h_cc a b h_ab h_a_mono h_b_mono
    -- Milestone 6: Prove `c` is an upper bound of `X`.
    have hc_ub : c ∈ upperBounds X := by
      intro x hx_X
      by_contra h_lt
      have h_cx : c < x := lt_of_not_ge h_lt
      obtain ⟨N, hN⟩ := h_len_shrink (x - c) (sub_pos.mpr h_cx)
      have h_c_mem := hc N
      have h_bN_lt : b N < x := by linarith [h_c_mem.1, h_c_mem.2, hN]
      have h_x_le_bN : x ≤ b N := (h_inv N).2 hx_X
      linarith
    -- Milestone 7: Prove `c` is the least upper bound of `X`.
    have hc_least : ∀ y ∈ upperBounds X, c ≤ y := by
      intro y hy_ub
      by_contra h_lt
      have h_yc : y < c := lt_of_not_ge h_lt
      obtain ⟨N, hN⟩ := h_len_shrink (c - y) (sub_pos.mpr h_yc)
      have h_c_mem := hc N
      have h_y_lt_aN : y < a N := by linarith [h_c_mem.1, h_c_mem.2, hN]
      have haN_ub : a N ∈ upperBounds X := by
        intro x hx_X
        exact le_of_lt (lt_of_le_of_lt (hy_ub hx_X) h_y_lt_aN)
      exact (h_inv N).1 haN_ub
    exact ⟨c, hc_ub, hc_least⟩

end Proposition1

section Proposition2

-- Zone 4: Private Helper Lemmas for Proposition 2

/--
Establishes that a monotone sequence `a : ℕ → F` with finite range is eventually constant.
-/
private lemma monotone_finite_range_eventually_const
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a : ℕ → F)
    (h_mono : ∀ m n : ℕ, m ≤ n → a m ≤ a n)
    (h_fin : (Set.range a).Finite) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → a k = a N := by
  classical
  let S : Finset F := h_fin.toFinset
  have hS_ne : S.Nonempty := ⟨a 0, h_fin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  let m : F := S.max' hS_ne
  have hm_mem : m ∈ Set.range a := h_fin.mem_toFinset.mp (Finset.max'_mem S hS_ne)
  obtain ⟨N, hN⟩ := hm_mem
  refine ⟨N, fun k hk => ?_⟩
  have h_le₁ : a N ≤ a k := h_mono N k hk
  have h_le₂ : a k ≤ a N := by
    rw [hN]
    exact Finset.le_max' S (a k) (h_fin.mem_toFinset.mpr ⟨k, rfl⟩)
  exact le_antisymm h_le₂ h_le₁

-- Zone 5: Primary Target Theorems (Proposition 2)

/--
Establishes the first part of Proposition 2: in any linearly ordered field `F`, the
Bolzano-Weierstrass Principle implies the Principle of Archimedes.
-/
theorem bolzano_weierstrass_implies_archimedes
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_bw : BolzanoWeierstrassProp F) :
    ArchimedesProp F := by
  classical
  by_contra h_not_arch
  -- Milestone 1: Deduce that `Set.range (Nat.cast : ℕ → F)` is bounded above and below, and infinite.
  have h_bdd_above : BddAbove (Set.range (Nat.cast : ℕ → F)) := by
    have h_ex : ∃ x : F, ∀ n : ℕ, (n : F) ≤ x := by
      simpa [ArchimedesProp] using h_not_arch
    obtain ⟨x, hx⟩ := h_ex
    refine ⟨x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hx n
  have h_bdd_below : BddBelow (Set.range (Nat.cast : ℕ → F)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Nat.cast_nonneg n
  have h_inf : (Set.range (Nat.cast : ℕ → F)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  -- Milestone 2: Obtain a limit point `c` and examine `U_{1/2}(c) = (c - 1/2, c + 1/2)`.
  obtain ⟨c, hc⟩ := h_bw (Set.range (Nat.cast : ℕ → F)) h_inf h_bdd_below h_bdd_above
  have h_half_pos : (0 : F) < 1 / 2 := by norm_num
  have h_nbhd_inf : (Set.range (Nat.cast : ℕ → F) ∩ Set.Ioo (c - 1 / 2) (c + 1 / 2)).Infinite :=
    hc (1 / 2) h_half_pos
  -- Milestone 3: Extract two distinct natural numbers inside `(c - 1/2, c + 1/2)` for a contradiction.
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := h_nbhd_inf.nontrivial
  obtain ⟨⟨n₁, rfl⟩, hx₁_Ioo⟩ := hx₁
  obtain ⟨⟨n₂, rfl⟩, hx₂_Ioo⟩ := hx₂
  have hn_ne : n₁ ≠ n₂ := fun h => hne (congrArg Nat.cast h)
  rcases lt_or_gt_of_ne hn_ne with h_lt | h_gt
  · have h_step : (n₁ : F) + 1 ≤ (n₂ : F) := by exact_mod_cast h_lt
    linarith [hx₁_Ioo.1, hx₁_Ioo.2, hx₂_Ioo.1, hx₂_Ioo.2]
  · have h_step : (n₂ : F) + 1 ≤ (n₁ : F) := by exact_mod_cast h_gt
    linarith [hx₁_Ioo.1, hx₁_Ioo.2, hx₂_Ioo.1, hx₂_Ioo.2]

/--
Establishes the second part of Proposition 2: in any linearly ordered field `F`, the
Bolzano-Weierstrass Principle implies the Cauchy-Cantor Nested Intervals Principle.
-/
theorem bolzano_weierstrass_implies_cauchy_cantor
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_bw : BolzanoWeierstrassProp F) :
    CauchyCantorProp F := by
  intro a b h_ab h_a_mono h_b_mono
  classical
  -- Milestone 1: Establish global monotonicity `a m ≤ a n`, `b n ≤ b m`, and `a m ≤ b n`.
  have h_a_le : ∀ m n : ℕ, m ≤ n → a m ≤ a n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans ih (h_a_mono k)
  have h_b_le : ∀ m n : ℕ, m ≤ n → b n ≤ b m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans (h_b_mono k) ih
  have h_all_le : ∀ m n : ℕ, a m ≤ b n := by
    intro m n
    calc
      a m ≤ a (max m n) := h_a_le m (max m n) (le_max_left m n)
      _ ≤ b (max m n) := h_ab (max m n)
      _ ≤ b n := h_b_le n (max m n) (le_max_right m n)
  let A : Set F := Set.range a
  -- Milestone 2: Split on whether `A = Set.range a` is finite or infinite.
  by_cases h_fin : A.Finite
  · -- Case 1: `A` is finite, so `{a n}` is eventually constant at some `c = a N`.
    obtain ⟨N, hN⟩ := monotone_finite_range_eventually_const a h_a_le h_fin
    refine ⟨a N, fun n => ?_⟩
    let k : ℕ := max n N
    have h_ak : a k = a N := hN k (le_max_right n N)
    refine ⟨?_, ?_⟩
    · calc
        a n ≤ a k := h_a_le n k (le_max_left n N)
        _ = a N := h_ak
    · calc
        a N = a k := h_ak.symm
        _ ≤ b k := h_ab k
        _ ≤ b n := h_b_le n k (le_max_left n N)
  · -- Case 2: `A` is infinite and bounded inside `[a 0, b 0]`, so it has a limit point `c`.
    have h_inf : A.Infinite := h_fin
    have h_bdd_below : BddBelow A := by
      refine ⟨a 0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact h_a_le 0 k (Nat.zero_le k)
    have h_bdd_above : BddAbove A := by
      refine ⟨b 0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact h_all_le k 0
    obtain ⟨c, hc⟩ := h_bw A h_inf h_bdd_below h_bdd_above
    refine ⟨c, fun n => ⟨?_, ?_⟩⟩
    · -- Verify `a n ≤ c`.
      by_contra h_lt
      have h_ca : c < a n := lt_of_not_ge h_lt
      have h_eps : 0 < a n - c := sub_pos.mpr h_ca
      have h_sub : A ∩ Set.Ioo (c - (a n - c)) (c + (a n - c)) ⊆ a '' ↑(Finset.range n) := by
        rintro x ⟨⟨k, rfl⟩, _, hk_upper⟩
        have hk_lt_n : k < n := by
          by_contra h_ge
          have h_nk : n ≤ k := Nat.le_of_not_lt h_ge
          have h_le : a n ≤ a k := h_a_le n k h_nk
          linarith
        exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt_n), rfl⟩
      have h_fin_sub : (A ∩ Set.Ioo (c - (a n - c)) (c + (a n - c))).Finite :=
        ((Finset.range n).finite_toSet.image a).subset h_sub
      exact hc (a n - c) h_eps h_fin_sub
    · -- Verify `c ≤ b n`.
      by_contra h_lt
      have h_bc : b n < c := lt_of_not_ge h_lt
      have h_eps : 0 < c - b n := sub_pos.mpr h_bc
      have h_empty : A ∩ Set.Ioo (c - (c - b n)) (c + (c - b n)) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨k, rfl⟩ h_lower _
        have h_ak_bn : a k ≤ b n := h_all_le k n
        linarith
      have h_fin_empty : (A ∩ Set.Ioo (c - (c - b n)) (c + (c - b n))).Finite := by
        rw [h_empty]
        exact Set.finite_empty
      exact hc (c - b n) h_eps h_fin_empty

/--
Establishes Proposition 2 in full: in any linearly ordered field `F`, the Bolzano-Weierstrass
Principle implies the Least Upper Bound Principle.
-/
theorem bolzano_weierstrass_implies_lub
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_bw : BolzanoWeierstrassProp F) :
    LeastUpperBoundProp F :=
  cauchy_cantor_archimedes_implies_lub
    (bolzano_weierstrass_implies_cauchy_cantor h_bw)
    (bolzano_weierstrass_implies_archimedes h_bw)

end Proposition2

section Proposition3

-- Zone 5: Primary Target Theorem (Proposition 3)

/--
Establishes Proposition 3: in any linearly ordered field `F`, the Borel-Lebesgue Finite
Covering Principle implies the Least Upper Bound Principle.
-/
theorem borel_lebesgue_implies_lub
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_bl : BorelLebesgueProp F) :
    LeastUpperBoundProp F := by
  intro X h_ne h_bdd
  classical
  by_contra h_no_lub
  let M : Set F := upperBounds X
  -- Milestone 1: Deduce that `M` has no minimum, `X ∩ M = ∅`, and `X` has no maximum.
  have h_no_min : ∀ y ∈ M, ∃ y' ∈ M, y' < y := by
    intro y hy_M
    by_contra h_all
    apply h_no_lub
    refine ⟨y, hy_M, fun z hz_M => ?_⟩
    by_contra h_lt
    exact h_all ⟨z, hz_M, lt_of_not_ge h_lt⟩
  have h_disj : ∀ x ∈ X, x ∉ M := by
    intro x hx_X hx_M
    apply h_no_lub
    exact ⟨x, hx_M, fun y hy_M => hy_M hx_X⟩
  have h_not_ub : ∀ x : F, x ∉ M → ∃ x' ∈ X, x < x' := by
    intro x hx_not_M
    by_contra h_all
    apply hx_not_M
    intro x' hx'_X
    by_contra h_lt
    exact h_all ⟨x', hx'_X, lt_of_not_ge h_lt⟩
  -- Milestone 2: Pick `a ∈ X` and `b ∈ M` (so `a < b`) and build the open interval cover of `[a, b]`.
  obtain ⟨a, ha_X⟩ := h_ne
  obtain ⟨b, hb_M⟩ := h_bdd
  have ha_not_M : a ∉ M := h_disj a ha_X
  have h_ab : a < b := by
    by_contra h_ba
    have h_le : b ≤ a := le_of_not_gt h_ba
    have ha_M : a ∈ M := fun x hx => le_trans (hb_M hx) h_le
    exact ha_not_M ha_M
  let u : Set.Icc a b → F := fun z =>
    if hz : z.val ∈ M then Classical.choose (h_no_min z.val hz) else a - 1
  let v : Set.Icc a b → F := fun z =>
    if hz : z.val ∈ M then b + 1 else Classical.choose (h_not_ub z.val hz)
  have h_cover : Set.Icc a b ⊆ ⋃ z : Set.Icc a b, Set.Ioo (u z) (v z) := by
    intro z hz_Icc
    refine Set.mem_iUnion.mpr ⟨⟨z, hz_Icc⟩, ?_⟩
    by_cases hz_M : z ∈ M
    · have hy' := Classical.choose_spec (h_no_min z hz_M)
      dsimp [u, v]
      split_ifs
      exact ⟨hy'.2, lt_of_le_of_lt hz_Icc.2 (lt_add_one b)⟩
    · have hx' := Classical.choose_spec (h_not_ub z hz_M)
      dsimp [u, v]
      split_ifs
      exact ⟨lt_of_lt_of_le (sub_one_lt a) hz_Icc.1, hx'.2⟩
  -- Milestone 3: Extract a finite subcover `s` via Borel-Lebesgue and split into `sM` and `sX`.
  obtain ⟨s, hs⟩ := h_bl a b (Set.Icc a b) u v (le_of_lt h_ab) h_cover
  let sM : Finset (Set.Icc a b) := s.filter (fun z => z.val ∈ M)
  let sX : Finset (Set.Icc a b) := s.filter (fun z => z.val ∉ M)
  have hsM_ne : sM.Nonempty := by
    have hb_Icc : b ∈ Set.Icc a b := ⟨le_of_lt h_ab, le_rfl⟩
    obtain ⟨z, hz_s, hz_Ioo⟩ := Set.mem_iUnion₂.mp (hs hb_Icc)
    refine ⟨z, Finset.mem_filter.mpr ⟨hz_s, ?_⟩⟩
    by_contra hz_not_M
    dsimp [v] at hz_Ioo
    split_ifs at hz_Ioo
    have hx' := Classical.choose_spec (h_not_ub z.val hz_not_M)
    have h_le : Classical.choose (h_not_ub z.val hz_not_M) ≤ b := hb_M hx'.1
    linarith [hz_Ioo.2]
  have hsX_ne : sX.Nonempty := by
    have ha_Icc : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt h_ab⟩
    obtain ⟨z, hz_s, hz_Ioo⟩ := Set.mem_iUnion₂.mp (hs ha_Icc)
    refine ⟨z, Finset.mem_filter.mpr ⟨hz_s, ?_⟩⟩
    by_contra hz_M
    dsimp [u] at hz_Ioo
    split_ifs at hz_Ioo
    have hy' := Classical.choose_spec (h_no_min z.val hz_M)
    have h_le : a ≤ Classical.choose (h_no_min z.val hz_M) := hy'.1 ha_X
    linarith [hz_Ioo.1]
  -- Milestone 4: Define `y_star = min_{z ∈ sM} u z` and `x_star = max_{z ∈ sX} v z`.
  let y_star : F := (sM.image u).min' (sM.image_nonempty.mpr hsM_ne)
  let x_star : F := (sX.image v).max' (sX.image_nonempty.mpr hsX_ne)
  have hy_star_mem : y_star ∈ M := by
    obtain ⟨z, hz_sM, hz_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (sM.image u) (sM.image_nonempty.mpr hsM_ne))
    have hz_M : z.val ∈ M := (Finset.mem_filter.mp hz_sM).2
    have hy' := Classical.choose_spec (h_no_min z.val hz_M)
    dsimp only [y_star]
    rw [← hz_eq]
    dsimp [u]
    split_ifs
    exact hy'.1
  have hx_star_mem : x_star ∈ X := by
    obtain ⟨z, hz_sX, hz_eq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (sX.image v) (sX.image_nonempty.mpr hsX_ne))
    have hz_not_M : z.val ∉ M := (Finset.mem_filter.mp hz_sX).2
    have hx' := Classical.choose_spec (h_not_ub z.val hz_not_M)
    dsimp only [x_star]
    rw [← hz_eq]
    dsimp [v]
    split_ifs
    exact hx'.1
  -- Milestone 5: Show `y_star ∈ [a, b]` and derive `y_star < x_star` against `x_star ≤ y_star`.
  have ha_lt_y_star : a < y_star := by
    by_contra h_le
    have h_y_le_a : y_star ≤ a := le_of_not_gt h_le
    have ha_M : a ∈ M := fun x hx => le_trans (hy_star_mem hx) h_y_le_a
    exact ha_not_M ha_M
  have hy_star_lt_b : y_star < b := by
    obtain ⟨z₁, hz₁_sM⟩ := hsM_ne
    have hz₁_M : z₁.val ∈ M := (Finset.mem_filter.mp hz₁_sM).2
    have hy₁' := Classical.choose_spec (h_no_min z₁.val hz₁_M)
    have h_min_le : y_star ≤ u z₁ := Finset.min'_le _ _ (Finset.mem_image_of_mem u hz₁_sM)
    dsimp [u] at h_min_le
    split_ifs at h_min_le
    exact lt_of_le_of_lt h_min_le (lt_of_lt_of_le hy₁'.2 z₁.property.2)
  have hy_star_Icc : y_star ∈ Set.Icc a b := ⟨le_of_lt ha_lt_y_star, le_of_lt hy_star_lt_b⟩
  obtain ⟨z, hz_s, hz_Ioo⟩ := Set.mem_iUnion₂.mp (hs hy_star_Icc)
  by_cases hz_M : z.val ∈ M
  · have hz_sM : z ∈ sM := Finset.mem_filter.mpr ⟨hz_s, hz_M⟩
    have h_min_le : y_star ≤ u z := Finset.min'_le _ _ (Finset.mem_image_of_mem u hz_sM)
    linarith [hz_Ioo.1]
  · have hz_sX : z ∈ sX := Finset.mem_filter.mpr ⟨hz_s, hz_M⟩
    have h_le_max : v z ≤ x_star := Finset.le_max' _ _ (Finset.mem_image_of_mem v hz_sX)
    have h_y_lt_x : y_star < x_star := lt_of_lt_of_le hz_Ioo.2 h_le_max
    have h_x_le_y : x_star ≤ y_star := hy_star_mem hx_star_mem
    linarith

end Proposition3

section Proposition4

-- Zone 5: Primary Target Theorems (Proposition 4)

/--
Establishes the first part of Proposition 4: in any linearly ordered field `F`, the Greatest
Lower Bound Principle implies the Least Upper Bound Principle via negation reflection.
-/
theorem glb_implies_lub
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_glb : GreatestLowerBoundProp F) :
    LeastUpperBoundProp F := by
  intro X h_ne h_bdd
  -- Milestone 1: Form the reflected set `negX = {-x | x ∈ X}` and verify it is non-empty and bounded below.
  let negX : Set F := Neg.neg '' X
  have h_negX_ne : negX.Nonempty := by
    obtain ⟨x, hx⟩ := h_ne
    exact ⟨-x, x, hx, rfl⟩
  have h_negX_bdd : BddBelow negX := by
    obtain ⟨M, hM⟩ := h_bdd
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hM hx)
  -- Milestone 2: Obtain `i = inf(negX)` and show `s = -i` is `sup X`.
  obtain ⟨i, hi_lb, hi_greatest⟩ := h_glb negX h_negX_ne h_negX_bdd
  refine ⟨-i, ?_, ?_⟩
  · intro x hx
    have h_neg_mem : -x ∈ negX := ⟨x, hx, rfl⟩
    have h_i_le : i ≤ -x := hi_lb h_neg_mem
    linarith
  · intro y hy
    have h_neg_y_lb : -y ∈ lowerBounds negX := by
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (hy hx)
    have h_neg_y_le_i : -y ≤ i := hi_greatest h_neg_y_lb
    linarith

/--
Establishes the second part of Proposition 4: in any linearly ordered field `F`, the Least
Upper Bound Principle implies the Chapter 1 Axiom of Completeness.
-/
theorem lub_implies_order_completeness
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_lub : LeastUpperBoundProp F) :
    OrderCompletenessProp F := by
  intro X Y hX hY h_sep
  -- Milestone 1: Any `y₀ ∈ Y` witnesses that `X` is bounded above.
  obtain ⟨y₀, hy₀⟩ := hY
  have h_bdd : BddAbove X := ⟨y₀, fun x hx => h_sep x hx y₀ hy₀⟩
  -- Milestone 2: Obtain `c = sup X` and verify separation `x ≤ c ≤ y`.
  obtain ⟨c, hc_ub, hc_least⟩ := h_lub X hX h_bdd
  refine ⟨c, hc_ub, ?_⟩
  intro y hy
  exact hc_least (fun x hx => h_sep x hx y hy)

end Proposition4

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas (Canonical Model `ℝ`)

/--
Certifies that `ℝ` satisfies `LeastUpperBoundProp ℝ`.
-/
lemma leastUpperBoundProp_real : LeastUpperBoundProp ℝ :=
  fun _ h_ne h_bdd => ⟨sSup _, isLUB_csSup h_ne h_bdd⟩

/--
Certifies that `ℝ` satisfies `GreatestLowerBoundProp ℝ`.
-/
lemma greatestLowerBoundProp_real : GreatestLowerBoundProp ℝ :=
  fun _ h_ne h_bdd => ⟨sInf _, isGLB_csInf h_ne h_bdd⟩

/--
Certifies that `ℝ` satisfies `OrderCompletenessProp ℝ`.
-/
lemma orderCompletenessProp_real : OrderCompletenessProp ℝ :=
  lub_implies_order_completeness leastUpperBoundProp_real

/--
Certifies that `ℝ` satisfies `ArchimedesProp ℝ`.
-/
lemma archimedesProp_real : ArchimedesProp ℝ :=
  fun x => exists_nat_gt x

/--
Certifies that `ℝ` satisfies `CauchyCantorProp ℝ`.
-/
lemma cauchyCantorProp_real : CauchyCantorProp ℝ := by
  intro a b h_ab h_a_mono h_b_mono
  have h_a_le : ∀ m n : ℕ, m ≤ n → a m ≤ a n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans ih (h_a_mono k)
  have h_b_le : ∀ m n : ℕ, m ≤ n → b n ≤ b m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans (h_b_mono k) ih
  have h_all_le : ∀ m n : ℕ, a m ≤ b n := by
    intro m n
    exact le_trans (h_a_le m (max m n) (le_max_left m n))
      (le_trans (h_ab (max m n)) (h_b_le n (max m n) (le_max_right m n)))
  have h_ne : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
  have h_bdd : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨k, rfl⟩; exact h_all_le k 0⟩
  have h_lub : IsLUB (Set.range a) (sSup (Set.range a)) := isLUB_csSup h_ne h_bdd
  refine ⟨sSup (Set.range a), fun n => ⟨?_, ?_⟩⟩
  · exact h_lub.1 ⟨n, rfl⟩
  · exact h_lub.2 (by rintro _ ⟨k, rfl⟩; exact h_all_le k n)

/--
Certifies that `ℝ` satisfies `BorelLebesgueProp ℝ`.
-/
lemma borelLebesgueProp_real : BorelLebesgueProp ℝ := by
  intro a b ι u v _ h_cover
  exact isCompact_Icc.elim_finite_subcover (fun i => Set.Ioo (u i) (v i))
    (fun _ => isOpen_Ioo) h_cover

/--
Certifies that `ℝ` satisfies `BolzanoWeierstrassProp ℝ`.
-/
lemma bolzanoWeierstrassProp_real : BolzanoWeierstrassProp ℝ := by
  intro A h_inf h_bdd_below h_bdd_above
  by_contra h_no_lp
  push Not at h_no_lp
  have h_fin_nbhd : ∀ x : ℝ, ∃ ε : ℝ, 0 < ε ∧ (A ∩ Set.Ioo (x - ε) (x + ε)).Finite := by
    intro x
    have h_not_lp := h_no_lp x
    unfold IsLimitPoint at h_not_lp
    push Not at h_not_lp
    exact h_not_lp
  choose ε hε_pos hε_fin using h_fin_nbhd
  obtain ⟨a, ha⟩ := h_bdd_below
  obtain ⟨b, hb⟩ := h_bdd_above
  have h_sub : A ⊆ Set.Icc a b := fun x hx => ⟨ha hx, hb hx⟩
  have h_ab : a ≤ b := by
    obtain ⟨x, hx⟩ := h_inf.nonempty
    exact le_trans (ha hx) (hb hx)
  have h_cover : Set.Icc a b ⊆ ⋃ x : ℝ, Set.Ioo (x - ε x) (x + ε x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, sub_lt_self x (hε_pos x), lt_add_of_pos_right x (hε_pos x)⟩
  obtain ⟨s, hs⟩ :=
    borelLebesgueProp_real a b ℝ (fun x => x - ε x) (fun x => x + ε x) h_ab h_cover
  have h_A_sub : A ⊆ ⋃ x ∈ s, A ∩ Set.Ioo (x - ε x) (x + ε x) := by
    intro y hy
    obtain ⟨x, hx_s, hy_Ioo⟩ := Set.mem_iUnion₂.mp (hs (h_sub hy))
    exact Set.mem_iUnion₂.mpr ⟨x, hx_s, hy, hy_Ioo⟩
  have h_A_fin : A.Finite := (s.finite_toSet.biUnion fun x _ => hε_fin x).subset h_A_sub
  exact h_inf h_A_fin

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.archimedesProp_iff_archimedean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms archimedesProp_iff_archimedean

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.cauchy_cantor_archimedes_implies_lub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_cantor_archimedes_implies_lub

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.bolzano_weierstrass_implies_archimedes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_implies_archimedes

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.bolzano_weierstrass_implies_cauchy_cantor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_implies_cauchy_cantor

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.bolzano_weierstrass_implies_lub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_implies_lub

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.borel_lebesgue_implies_lub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borel_lebesgue_implies_lub

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.glb_implies_lub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glb_implies_lub

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.lub_implies_order_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lub_implies_order_completeness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.leastUpperBoundProp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leastUpperBoundProp_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.greatestLowerBoundProp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms greatestLowerBoundProp_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.orderCompletenessProp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms orderCompletenessProp_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.archimedesProp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms archimedesProp_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.cauchyCantorProp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchyCantorProp_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.borelLebesgueProp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borelLebesgueProp_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.bolzanoWeierstrassProp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzanoWeierstrassProp_real

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3
