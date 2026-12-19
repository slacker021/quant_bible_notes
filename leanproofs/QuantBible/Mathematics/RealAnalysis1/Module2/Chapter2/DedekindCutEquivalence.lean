-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Propositions 1 and 2: Dedekind's Cut Theorem and Equivalence with Least Upper Bound Axiom
# Markdown Proof: [[Proof of Dedekind's Cut Theorem and Complete Equivalence]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field F]`, `[LinearOrder F]`,
  `[IsStrictOrderedRing F]`, encoding a linearly ordered field.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

section Proposition1

/--
Establishes Proposition 1: in a linearly ordered field satisfying the Least Upper Bound
Axiom, every Dedekind cut `(X, Y)` admits a unique separating element `c`, which is
either the maximum of `X` or the minimum of `Y`.
-/
theorem lub_implies_dedekind_cut
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_lub_axiom : ∀ S : Set F, S.Nonempty → BddAbove S → ∃ s : F, IsLUB S s)
    (X Y : Set F)
    (h_union : X ∪ Y = Set.univ)
    (h_disj : X ∩ Y = ∅)
    (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty)
    (h_sep : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y) :
    ∃! c : F,
      (∀ x ∈ X, x ≤ c) ∧
      (∀ y ∈ Y, c ≤ y) ∧
      ((c ∈ X ∧ IsGreatest X c) ∨ (c ∈ Y ∧ IsLeast Y c)) := by
  -- Milestone 1: Certify that `X` is bounded above by any element of `Y` and extract `c = sup X`.
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hX_bdd : BddAbove X := ⟨y₀, fun x hx => h_sep x hx y₀ hy₀⟩
  obtain ⟨c, hc_lub⟩ := h_lub_axiom X hX_ne hX_bdd
  have hc_upper : ∀ x ∈ X, x ≤ c := fun x hx => hc_lub.1 hx
  have hc_lower : ∀ y ∈ Y, c ≤ y := fun y hy => hc_lub.2 (fun x hx => h_sep x hx y hy)
  -- Milestone 2: Determine whether `c ∈ X` (maximum of `X`) or `c ∈ Y` (minimum of `Y`).
  have hc_mem : c ∈ X ∨ c ∈ Y := by
    have : c ∈ X ∪ Y := by rw [h_union]; trivial
    exact this
  have hc_ext : (c ∈ X ∧ IsGreatest X c) ∨ (c ∈ Y ∧ IsLeast Y c) := by
    rcases hc_mem with hcX | hcY
    · exact Or.inl ⟨hcX, hcX, hc_upper⟩
    · exact Or.inr ⟨hcY, hcY, hc_lower⟩
  -- Milestone 3: Prove uniqueness via the midpoint `m = (c₁ + c₂) / 2`.
  refine ⟨c, ⟨hc_upper, hc_lower, hc_ext⟩, ?_⟩
  intro c' ⟨hc'_upper, hc'_lower, _⟩
  by_contra h_ne
  have h_disj_unused := h_disj
  have _ := h_disj_unused
  rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
  · let m : F := (c' + c) / 2
    have hm_gt : c' < m := by dsimp only [m]; linarith
    have hm_lt : m < c := by dsimp only [m]; linarith
    have hm_not_X : m ∉ X := fun hmX => not_lt_of_ge (hc'_upper m hmX) hm_gt
    have hm_not_Y : m ∉ Y := fun hmY => not_lt_of_ge (hc_lower m hmY) hm_lt
    have hm_union : m ∈ X ∪ Y := by rw [h_union]; trivial
    rcases hm_union with hmX | hmY
    · exact hm_not_X hmX
    · exact hm_not_Y hmY
  · let m : F := (c + c') / 2
    have hm_gt : c < m := by dsimp only [m]; linarith
    have hm_lt : m < c' := by dsimp only [m]; linarith
    have hm_not_X : m ∉ X := fun hmX => not_lt_of_ge (hc_upper m hmX) hm_gt
    have hm_not_Y : m ∉ Y := fun hmY => not_lt_of_ge (hc'_lower m hmY) hm_lt
    have hm_union : m ∈ X ∪ Y := by rw [h_union]; trivial
    rcases hm_union with hmX | hmY
    · exact hm_not_X hmX
    · exact hm_not_Y hmY

/--
Certifies that the premises of `lub_implies_dedekind_cut` are jointly satisfiable
in `ℝ` by the non-trivial Dedekind cut `((-∞, 0], (0, ∞))`.
-/
lemma lub_implies_dedekind_cut_witness :
    ∃ (X Y : Set ℝ),
      (∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ s : ℝ, IsLUB S s) ∧
      X ∪ Y = Set.univ ∧
      X ∩ Y = ∅ ∧
      X.Nonempty ∧
      Y.Nonempty ∧
      (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) ∧
      X.Nontrivial ∧
      Y.Nontrivial := by
  refine ⟨Set.Iic (0 : ℝ), Set.Ioi (0 : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS_ne hS_bdd
    exact ⟨sSup S, isLUB_csSup hS_ne hS_bdd⟩
  · ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x 0
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx
    linarith
  · exact ⟨0, Set.mem_Iic.mpr le_rfl⟩
  · exact ⟨1, Set.mem_Ioi.mpr (by norm_num)⟩
  · intro x hx y hy
    exact le_trans hx (le_of_lt hy)
  · exact ⟨-1, Set.mem_Iic.mpr (by norm_num), 0, Set.mem_Iic.mpr le_rfl, by norm_num⟩
  · exact ⟨1, Set.mem_Ioi.mpr (by norm_num), 2, Set.mem_Ioi.mpr (by norm_num), by norm_num⟩

end Proposition1

section Proposition2

/--
Establishes Proposition 2: in a linearly ordered field satisfying Dedekind's Cut Principle,
every non-empty subset `A` bounded above possesses a least upper bound.
-/
theorem dedekind_cut_implies_lub
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_dedekind : ∀ X Y : Set F,
      X ∪ Y = Set.univ →
      X ∩ Y = ∅ →
      X.Nonempty →
      Y.Nonempty →
      (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) →
      ∃! c : F, (∀ x ∈ X, x ≤ c) ∧ (∀ y ∈ Y, c ≤ y))
    (A : Set F)
    (hA_ne : A.Nonempty)
    (hA_bdd : BddAbove A) :
    ∃ s : F, IsLUB A s := by
  -- Milestone 1: Define `Y` as the strict upper bounds of `A` and `X = F \ Y`.
  let Y : Set F := { y : F | ∀ a ∈ A, a < y }
  let X : Set F := { x : F | ∃ a ∈ A, x ≤ a }
  -- Milestone 2: Verify the Dedekind cut conditions for `(X, Y)`.
  have hX_ne : X.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    exact ⟨a₀, a₀, ha₀, le_rfl⟩
  have hY_ne : Y.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hA_bdd
    refine ⟨b₀ + 1, ?_⟩
    intro a ha
    have : a ≤ b₀ := hb₀ ha
    linarith
  have h_union : X ∪ Y = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_univ, iff_true, X, Y, Set.mem_ofPred_eq]
    by_cases h : ∀ a ∈ A, a < z
    · exact Or.inr h
    · push Not at h
      exact Or.inl h
  have h_disj : X ∩ Y = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, X, Y, Set.mem_ofPred_eq]
    rintro ⟨a, ha, hza⟩ h_all
    exact not_lt_of_ge hza (h_all a ha)
  have h_sep : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y := by
    rintro x ⟨a, ha, hxa⟩ y hy
    exact le_of_lt (lt_of_le_of_lt hxa (hy a ha))
  -- Milestone 3: Extract the unique cut element `c` and prove `IsLUB A c`.
  obtain ⟨c, ⟨hc_upper, hc_lower⟩, _⟩ := h_dedekind X Y h_union h_disj hX_ne hY_ne h_sep
  refine ⟨c, ?_, ?_⟩
  · intro a ha
    exact hc_upper a ⟨a, ha, le_rfl⟩
  · intro u hu
    by_contra h_gt
    have h_cu : u < c := not_le.mp h_gt
    let ε : F := (c - u) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have h_ue_mem : u + ε ∈ Y := by
      intro a ha
      have : a ≤ u := hu ha
      linarith
    have h_c_le : c ≤ u + ε := hc_lower (u + ε) h_ue_mem
    dsimp only [ε] at h_c_le
    linarith

/--
Certifies that the premises of `dedekind_cut_implies_lub` are jointly satisfiable
in `ℝ` by a non-trivial bounded-above set `A = [0, 1]`.
-/
lemma dedekind_cut_implies_lub_witness :
    ∃ A : Set ℝ,
      (∀ X Y : Set ℝ,
        X ∪ Y = Set.univ →
        X ∩ Y = ∅ →
        X.Nonempty →
        Y.Nonempty →
        (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) →
        ∃! c : ℝ, (∀ x ∈ X, x ≤ c) ∧ (∀ y ∈ Y, c ≤ y)) ∧
      A.Nonempty ∧
      BddAbove A ∧
      A.Nontrivial := by
  refine ⟨Set.Icc (0 : ℝ) 1, ?_, ⟨0, by norm_num, by norm_num⟩, ⟨1, fun _ hx => hx.2⟩,
    ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
  intro X Y h_union h_disj hX_ne hY_ne h_sep
  obtain ⟨c, ⟨hc_u, hc_l, _⟩, hc_uniq⟩ :=
    lub_implies_dedekind_cut (fun S h1 h2 => ⟨sSup S, isLUB_csSup h1 h2⟩)
      X Y h_union h_disj hX_ne hY_ne h_sep
  refine ⟨c, ⟨hc_u, hc_l⟩, ?_⟩
  intro c' ⟨hc'_u, hc'_l⟩
  apply hc_uniq c'
  refine ⟨hc'_u, hc'_l, ?_⟩
  have hc'_mem : c' ∈ X ∪ Y := by rw [h_union]; trivial
  rcases hc'_mem with hc'X | hc'Y
  · exact Or.inl ⟨hc'X, hc'X, hc'_u⟩
  · exact Or.inr ⟨hc'Y, hc'Y, hc'_l⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.lub_implies_dedekind_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lub_implies_dedekind_cut

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.lub_implies_dedekind_cut_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lub_implies_dedekind_cut_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.dedekind_cut_implies_lub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dedekind_cut_implies_lub

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.dedekind_cut_implies_lub_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dedekind_cut_implies_lub_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
