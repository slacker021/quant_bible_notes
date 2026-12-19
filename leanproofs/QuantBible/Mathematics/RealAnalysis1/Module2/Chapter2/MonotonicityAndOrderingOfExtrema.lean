-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Propositions 1, 2, and 3: Monotonicity and Ordering of Extrema
# Markdown Proof: [[Proof of Monotonicity and Ordering of Extrema]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

section Proposition1

/--
Establishes Proposition 1: for non-empty bounded subsets `A ⊆ B` of `ℝ`,
`sSup A ≤ sSup B` and `sInf B ≤ sInf A`.
-/
theorem extrema_monotonicity_of_subset
    (A B : Set ℝ)
    (hA_ne : A.Nonempty)
    (hB_bdd_above : BddAbove B)
    (hB_bdd_below : BddBelow B)
    (h_sub : A ⊆ B) :
    sSup A ≤ sSup B ∧ sInf B ≤ sInf A := by
  -- Milestone 1: Every element of `A` is bounded by `sInf B` and `sSup B`.
  have hB_ne : B.Nonempty := hA_ne.mono h_sub
  have hB_lub : IsLUB B (sSup B) := isLUB_csSup hB_ne hB_bdd_above
  have hB_glb : IsGLB B (sInf B) := isGLB_csInf hB_ne hB_bdd_below
  have h_upper : sSup B ∈ upperBounds A := fun a ha => hB_lub.1 (h_sub ha)
  have h_lower : sInf B ∈ lowerBounds A := fun a ha => hB_glb.1 (h_sub ha)
  -- Milestone 2: Invoke the defining extremal properties of `sSup A` and `sInf A`.
  constructor
  · exact csSup_le hA_ne h_upper
  · exact le_csInf hA_ne h_lower

/--
Certifies that the premises of `extrema_monotonicity_of_subset` are jointly satisfiable
by non-trivial intervals `[0, 1] ⊆ [-1, 2]`.
-/
lemma extrema_monotonicity_of_subset_witness :
    ∃ (A B : Set ℝ),
      A.Nonempty ∧
      BddAbove B ∧
      BddBelow B ∧
      A ⊆ B ∧
      A.Nontrivial ∧
      A ≠ B := by
  refine ⟨Set.Icc 0 1, Set.Icc (-1) 2, ⟨0, by norm_num, by norm_num⟩,
    ⟨2, fun _ hx => hx.2⟩, ⟨-1, fun _ hx => hx.1⟩, ?_,
    ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro h_eq
    have h2 : (2 : ℝ) ∈ Set.Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    rw [← h_eq] at h2
    linarith [h2.2]

end Proposition1

section Proposition2

/--
Establishes Proposition 2: for non-empty sets `X, Y ⊆ ℝ` satisfying `x ≤ y` for all
`x ∈ X` and `y ∈ Y`, the supremum of `X` does not exceed the infimum of `Y`.
-/
theorem sup_le_inf_of_separated
    (X Y : Set ℝ)
    (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty)
    (h_sep : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y) :
    sSup X ≤ sInf Y := by
  -- Milestone 1: Every `y ∈ Y` is an upper bound of `X`, so `sSup X ≤ y`.
  have h_sup_le_all : ∀ y ∈ Y, sSup X ≤ y := by
    intro y hy
    exact csSup_le hX_ne (fun x hx => h_sep x hx y hy)
  -- Milestone 2: `sSup X` is a lower bound of `Y`, hence `sSup X ≤ sInf Y`.
  exact le_csInf hY_ne h_sup_le_all

/--
Certifies that the premises of `sup_le_inf_of_separated` are jointly satisfiable
by non-trivial separated sets `[0, 1]` and `[2, 3]`.
-/
lemma sup_le_inf_of_separated_witness :
    ∃ (X Y : Set ℝ),
      X.Nonempty ∧
      Y.Nonempty ∧
      (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) ∧
      X.Nontrivial ∧
      Y.Nontrivial := by
  refine ⟨Set.Icc 0 1, Set.Icc 2 3,
    ⟨0, by norm_num, by norm_num⟩, ⟨2, by norm_num, by norm_num⟩, ?_,
    ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    ⟨2, ⟨by norm_num, by norm_num⟩, 3, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
  intro x hx y hy
  linarith [hx.2, hy.1]

end Proposition2

section Proposition3

/--
Establishes Proposition 3: for non-empty separated sets `X, Y ⊆ ℝ`, if either
`X ∪ Y = Set.univ` or for every `ε > 0` there exist `x ∈ X` and `y ∈ Y` with
`y - x < ε`, then `sSup X = sInf Y`.
-/
theorem sup_eq_inf_of_separated_and_tight
    (X Y : Set ℝ)
    (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty)
    (h_sep : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y)
    (h_tight : X ∪ Y = Set.univ ∨ ∀ ε : ℝ, 0 < ε → ∃ x ∈ X, ∃ y ∈ Y, y - x < ε) :
    sSup X = sInf Y := by
  -- Milestone 1: Establish `sSup X ≤ sInf Y` from Proposition 2 and proceed by contradiction.
  have h_le : sSup X ≤ sInf Y := sup_le_inf_of_separated X Y hX_ne hY_ne h_sep
  obtain ⟨y₀, hy₀⟩ := hY_ne
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hX_bdd : BddAbove X := ⟨y₀, fun x hx => h_sep x hx y₀ hy₀⟩
  have hY_bdd : BddBelow Y := ⟨x₀, fun y hy => h_sep x₀ hx₀ y hy⟩
  by_contra h_ne
  have h_lt : sSup X < sInf Y := lt_of_le_of_ne h_le h_ne
  rcases h_tight with h_union | h_close
  · -- Case 1: The midpoint `(sSup X + sInf Y) / 2` lies outside `X ∪ Y = Set.univ`.
    let c : ℝ := (sSup X + sInf Y) / 2
    have hc_gt : sSup X < c := by dsimp only [c]; linarith
    have hc_lt : c < sInf Y := by dsimp only [c]; linarith
    have hc_mem : c ∈ X ∪ Y := by rw [h_union]; trivial
    rcases hc_mem with hcX | hcY
    · have : c ≤ sSup X := le_csSup hX_bdd hcX
      linarith
    · have : sInf Y ≤ c := csInf_le hY_bdd hcY
      linarith
  · -- Case 2: Choose `ε₀ = sInf Y - sSup X > 0` and contradict `y - x < ε₀`.
    let ε₀ : ℝ := sInf Y - sSup X
    have hε_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith
    obtain ⟨x, hx, y, hy, h_diff⟩ := h_close ε₀ hε_pos
    have hx_le : x ≤ sSup X := le_csSup hX_bdd hx
    have hy_ge : sInf Y ≤ y := csInf_le hY_bdd hy
    dsimp only [ε₀] at h_diff
    linarith

/--
Certifies that the premises of `sup_eq_inf_of_separated_and_tight` are jointly satisfiable
by non-trivial sets `(-∞, 0]` and `(0, ∞)`.
-/
lemma sup_eq_inf_of_separated_and_tight_witness :
    ∃ (X Y : Set ℝ),
      X.Nonempty ∧
      Y.Nonempty ∧
      (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) ∧
      (X ∪ Y = Set.univ ∨ ∀ ε : ℝ, 0 < ε → ∃ x ∈ X, ∃ y ∈ Y, y - x < ε) ∧
      X.Nontrivial ∧
      Y.Nontrivial := by
  refine ⟨Set.Iic 0, Set.Ioi 0, ⟨0, Set.mem_Iic.mpr le_rfl⟩, ⟨1, Set.mem_Ioi.mpr (by norm_num)⟩,
    ?_, Or.inl ?_,
    ⟨-1, Set.mem_Iic.mpr (by norm_num), 0, Set.mem_Iic.mpr le_rfl, by norm_num⟩,
    ⟨1, Set.mem_Ioi.mpr (by norm_num), 2, Set.mem_Ioi.mpr (by norm_num), by norm_num⟩⟩
  · intro x hx y hy
    exact le_trans hx (le_of_lt hy)
  · ext z
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt z 0

end Proposition3

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.extrema_monotonicity_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extrema_monotonicity_of_subset

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.extrema_monotonicity_of_subset_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extrema_monotonicity_of_subset_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sup_le_inf_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sup_le_inf_of_separated

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sup_le_inf_of_separated_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sup_le_inf_of_separated_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sup_eq_inf_of_separated_and_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sup_eq_inf_of_separated_and_tight

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sup_eq_inf_of_separated_and_tight_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sup_eq_inf_of_separated_and_tight_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
