-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Propositions 1 and 2: Algebraic Operations on Bounded Sets
# Markdown Proof: [[Proof of Algebraic Operations on Bounded Sets]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Minkowski sum and product are represented canonically via `Set.image2 (· + ·)`
  and `Set.image2 (· * ·)`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

section Proposition1

/--
Establishes that the supremum of the Minkowski sum `A + B` of two non-empty
bounded-above subsets of `ℝ` equals `sSup A + sSup B`.
-/
theorem sup_minkowski_add
    (A B : Set ℝ)
    (hA_ne : A.Nonempty)
    (hB_ne : B.Nonempty)
    (hA_bdd : BddAbove A)
    (hB_bdd : BddAbove B) :
    sSup (Set.image2 (· + ·) A B) = sSup A + sSup B := by
  have hAB_ne : (Set.image2 (· + ·) A B).Nonempty := hA_ne.image2 hB_ne
  -- Milestone 1: Establish `sSup (A + B) ≤ sSup A + sSup B`.
  have h_ub : sSup A + sSup B ∈ upperBounds (Set.image2 (· + ·) A B) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_le_add (le_csSup hA_bdd ha) (le_csSup hB_bdd hb)
  have hAB_bdd : BddAbove (Set.image2 (· + ·) A B) := ⟨sSup A + sSup B, h_ub⟩
  have h_le : sSup (Set.image2 (· + ·) A B) ≤ sSup A + sSup B := csSup_le hAB_ne h_ub
  -- Milestone 2: Establish `sSup A + sSup B ≤ sSup (A + B)` via the `ε / 2` argument.
  apply le_antisymm h_le
  by_contra h_lt_neg
  have h_lt : sSup (Set.image2 (· + ·) A B) < sSup A + sSup B := not_le.mp h_lt_neg
  set ε : ℝ := sSup A + sSup B - sSup (Set.image2 (· + ·) A B) with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; linarith
  obtain ⟨a, ha, ha_gt⟩ : ∃ a ∈ A, sSup A - ε / 2 < a := by
    by_contra h_all
    push Not at h_all
    have : sSup A ≤ sSup A - ε / 2 := csSup_le hA_ne h_all
    linarith
  obtain ⟨b, hb, hb_gt⟩ : ∃ b ∈ B, sSup B - ε / 2 < b := by
    by_contra h_all
    push Not at h_all
    have : sSup B ≤ sSup B - ε / 2 := csSup_le hB_ne h_all
    linarith
  have h_mem : a + b ∈ Set.image2 (· + ·) A B := ⟨a, ha, b, hb, rfl⟩
  have h_ab_le : a + b ≤ sSup (Set.image2 (· + ·) A B) := le_csSup hAB_bdd h_mem
  rw [hε_def] at ha_gt hb_gt
  linarith

/--
Establishes that the infimum of the Minkowski sum `A + B` of two non-empty
bounded-below subsets of `ℝ` equals `sInf A + sInf B`.
-/
theorem inf_minkowski_add
    (A B : Set ℝ)
    (hA_ne : A.Nonempty)
    (hB_ne : B.Nonempty)
    (hA_bdd : BddBelow A)
    (hB_bdd : BddBelow B) :
    sInf (Set.image2 (· + ·) A B) = sInf A + sInf B := by
  have hAB_ne : (Set.image2 (· + ·) A B).Nonempty := hA_ne.image2 hB_ne
  -- Milestone 1: Establish `sInf A + sInf B ≤ sInf (A + B)`.
  have h_lb : sInf A + sInf B ∈ lowerBounds (Set.image2 (· + ·) A B) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_le_add (csInf_le hA_bdd ha) (csInf_le hB_bdd hb)
  have hAB_bdd : BddBelow (Set.image2 (· + ·) A B) := ⟨sInf A + sInf B, h_lb⟩
  have h_ge : sInf A + sInf B ≤ sInf (Set.image2 (· + ·) A B) := le_csInf hAB_ne h_lb
  -- Milestone 2: Establish `sInf (A + B) ≤ sInf A + sInf B` via the `ε / 2` argument.
  apply le_antisymm _ h_ge
  by_contra h_lt_neg
  have h_lt : sInf A + sInf B < sInf (Set.image2 (· + ·) A B) := not_le.mp h_lt_neg
  set ε : ℝ := sInf (Set.image2 (· + ·) A B) - (sInf A + sInf B) with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; linarith
  obtain ⟨a, ha, ha_lt⟩ : ∃ a ∈ A, a < sInf A + ε / 2 := by
    by_contra h_all
    push Not at h_all
    have : sInf A + ε / 2 ≤ sInf A := le_csInf hA_ne h_all
    linarith
  obtain ⟨b, hb, hb_lt⟩ : ∃ b ∈ B, b < sInf B + ε / 2 := by
    by_contra h_all
    push Not at h_all
    have : sInf B + ε / 2 ≤ sInf B := le_csInf hB_ne h_all
    linarith
  have h_mem : a + b ∈ Set.image2 (· + ·) A B := ⟨a, ha, b, hb, rfl⟩
  have h_le_ab : sInf (Set.image2 (· + ·) A B) ≤ a + b := csInf_le hAB_bdd h_mem
  rw [hε_def] at ha_lt hb_lt
  linarith

/--
Certifies that the premises of `sup_minkowski_add` and `inf_minkowski_add` are jointly
satisfiable by non-trivial bounded intervals `[0, 1]` and `[2, 4]`.
-/
lemma minkowski_add_witness :
    ∃ (A B : Set ℝ),
      A.Nonempty ∧
      B.Nonempty ∧
      BddAbove A ∧
      BddAbove B ∧
      BddBelow A ∧
      BddBelow B ∧
      A.Nontrivial ∧
      B.Nontrivial := by
  refine ⟨Set.Icc 0 1, Set.Icc 2 4,
    ⟨0, by norm_num, by norm_num⟩, ⟨2, by norm_num, by norm_num⟩,
    ⟨1, fun _ hx => hx.2⟩, ⟨4, fun _ hx => hx.2⟩,
    ⟨0, fun _ hx => hx.1⟩, ⟨2, fun _ hx => hx.1⟩,
    ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    ⟨2, ⟨by norm_num, by norm_num⟩, 4, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩

end Proposition1

section Proposition2

/--
Establishes that the supremum of the Minkowski product `A * B` of two non-empty
bounded-above sets of non-negative real numbers equals `sSup A * sSup B`.
-/
theorem sup_minkowski_mul
    (A B : Set ℝ)
    (hA_ne : A.Nonempty)
    (hB_ne : B.Nonempty)
    (hA_bdd : BddAbove A)
    (hB_bdd : BddAbove B)
    (hA_nonneg : ∀ a ∈ A, 0 ≤ a)
    (hB_nonneg : ∀ b ∈ B, 0 ≤ b) :
    sSup (Set.image2 (· * ·) A B) = sSup A * sSup B := by
  have hAB_ne : (Set.image2 (· * ·) A B).Nonempty := hA_ne.image2 hB_ne
  have ⟨a₀, ha₀⟩ := hA_ne
  have ⟨b₀, hb₀⟩ := hB_ne
  have hMA_nonneg : 0 ≤ sSup A := le_trans (hA_nonneg a₀ ha₀) (le_csSup hA_bdd ha₀)
  have hMB_nonneg : 0 ≤ sSup B := le_trans (hB_nonneg b₀ hb₀) (le_csSup hB_bdd hb₀)
  -- Milestone 1: Establish `sSup (A * B) ≤ sSup A * sSup B`.
  have h_ub : sSup A * sSup B ∈ upperBounds (Set.image2 (· * ·) A B) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_le_mul (le_csSup hA_bdd ha) (le_csSup hB_bdd hb) (hB_nonneg b hb) hMA_nonneg
  have hAB_bdd : BddAbove (Set.image2 (· * ·) A B) := ⟨sSup A * sSup B, h_ub⟩
  have h_le : sSup (Set.image2 (· * ·) A B) ≤ sSup A * sSup B := csSup_le hAB_ne h_ub
  -- Milestone 2: Handle the degenerate boundary cases `sSup A = 0` or `sSup B = 0`.
  apply le_antisymm h_le
  by_cases h_zero : sSup A = 0 ∨ sSup B = 0
  · rcases h_zero with hA0 | hB0
    · rw [hA0, zero_mul]
      exact le_trans (mul_nonneg (hA_nonneg a₀ ha₀) (hB_nonneg b₀ hb₀))
        (le_csSup hAB_bdd ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
    · rw [hB0, mul_zero]
      exact le_trans (mul_nonneg (hA_nonneg a₀ ha₀) (hB_nonneg b₀ hb₀))
        (le_csSup hAB_bdd ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
  · -- Milestone 3: For `sSup A > 0` and `sSup B > 0`, apply the `δ`-approximation argument.
    push Not at h_zero
    have hMA_pos : 0 < sSup A := lt_of_le_of_ne hMA_nonneg (Ne.symm h_zero.1)
    have hMB_pos : 0 < sSup B := lt_of_le_of_ne hMB_nonneg (Ne.symm h_zero.2)
    by_contra h_lt_neg
    have h_lt : sSup (Set.image2 (· * ·) A B) < sSup A * sSup B := not_le.mp h_lt_neg
    set ε : ℝ := sSup A * sSup B - sSup (Set.image2 (· * ·) A B) with hε_def
    have hε_pos : 0 < ε := by rw [hε_def]; linarith
    let δ : ℝ := min (min (sSup A) (sSup B)) (ε / (sSup A + sSup B)) / 2
    have h_sum_pos : 0 < sSup A + sSup B := by linarith
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      have h1 : 0 < min (sSup A) (sSup B) := lt_min hMA_pos hMB_pos
      have h2 : 0 < ε / (sSup A + sSup B) := div_pos hε_pos h_sum_pos
      have h3 : 0 < min (min (sSup A) (sSup B)) (ε / (sSup A + sSup B)) := lt_min h1 h2
      linarith
    have hδ_lt_A : δ < sSup A := by
      dsimp only [δ]
      have h1 : min (min (sSup A) (sSup B)) (ε / (sSup A + sSup B)) ≤ sSup A :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hδ_lt_B : δ < sSup B := by
      dsimp only [δ]
      have h1 : min (min (sSup A) (sSup B)) (ε / (sSup A + sSup B)) ≤ sSup B :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hδ_lt_ratio : δ < ε / (sSup A + sSup B) := by
      dsimp only [δ]
      have h1 : min (min (sSup A) (sSup B)) (ε / (sSup A + sSup B)) ≤ ε / (sSup A + sSup B) :=
        min_le_right _ _
      have h2 : 0 < ε / (sSup A + sSup B) := div_pos hε_pos h_sum_pos
      linarith
    have hδ_mul_lt : δ * (sSup A + sSup B) < ε := (lt_div_iff₀ h_sum_pos).mp hδ_lt_ratio
    obtain ⟨a, ha, ha_gt⟩ : ∃ a ∈ A, sSup A - δ < a := by
      by_contra h_all
      push Not at h_all
      have : sSup A ≤ sSup A - δ := csSup_le hA_ne h_all
      linarith
    obtain ⟨b, hb, hb_gt⟩ : ∃ b ∈ B, sSup B - δ < b := by
      by_contra h_all
      push Not at h_all
      have : sSup B ≤ sSup B - δ := csSup_le hB_ne h_all
      linarith
    have h_prod_gt : (sSup A - δ) * (sSup B - δ) < a * b :=
      mul_lt_mul'' ha_gt hb_gt (by linarith) (by linarith)
    have h_ab_le : a * b ≤ sSup (Set.image2 (· * ·) A B) :=
      le_csSup hAB_bdd ⟨a, ha, b, hb, rfl⟩
    have h_sq_pos : 0 < δ ^ 2 := by positivity
    rw [hε_def] at hδ_mul_lt
    nlinarith

/--
Establishes that the infimum of the Minkowski product `A * B` of two non-empty
sets of non-negative real numbers equals `sInf A * sInf B`.
-/
theorem inf_minkowski_mul
    (A B : Set ℝ)
    (hA_ne : A.Nonempty)
    (hB_ne : B.Nonempty)
    (hA_nonneg : ∀ a ∈ A, 0 ≤ a)
    (hB_nonneg : ∀ b ∈ B, 0 ≤ b) :
    sInf (Set.image2 (· * ·) A B) = sInf A * sInf B := by
  have hAB_ne : (Set.image2 (· * ·) A B).Nonempty := hA_ne.image2 hB_ne
  have hA_bdd : BddBelow A := ⟨0, hA_nonneg⟩
  have hB_bdd : BddBelow B := ⟨0, hB_nonneg⟩
  have hmA_nonneg : 0 ≤ sInf A := le_csInf hA_ne hA_nonneg
  have hmB_nonneg : 0 ≤ sInf B := le_csInf hB_ne hB_nonneg
  -- Milestone 1: Establish `sInf A * sInf B ≤ sInf (A * B)`.
  have h_lb : sInf A * sInf B ∈ lowerBounds (Set.image2 (· * ·) A B) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_le_mul (csInf_le hA_bdd ha) (csInf_le hB_bdd hb) hmB_nonneg (hA_nonneg a ha)
  have hAB_bdd : BddBelow (Set.image2 (· * ·) A B) := ⟨sInf A * sInf B, h_lb⟩
  have h_ge : sInf A * sInf B ≤ sInf (Set.image2 (· * ·) A B) := le_csInf hAB_ne h_lb
  -- Milestone 2: Establish `sInf (A * B) ≤ sInf A * sInf B` via the `δ`-approximation argument.
  apply le_antisymm _ h_ge
  by_contra h_lt_neg
  have h_lt : sInf A * sInf B < sInf (Set.image2 (· * ·) A B) := not_le.mp h_lt_neg
  set ε : ℝ := sInf (Set.image2 (· * ·) A B) - sInf A * sInf B with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; linarith
  let δ : ℝ := min 1 (ε / (sInf A + sInf B + 1)) / 2
  have h_den_pos : 0 < sInf A + sInf B + 1 := by linarith
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h1 : 0 < ε / (sInf A + sInf B + 1) := div_pos hε_pos h_den_pos
    have h2 : 0 < min 1 (ε / (sInf A + sInf B + 1)) := lt_min (by norm_num) h1
    linarith
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    have : min 1 (ε / (sInf A + sInf B + 1)) ≤ 1 := min_le_left _ _
    linarith
  have hδ_lt_ratio : δ < ε / (sInf A + sInf B + 1) := by
    dsimp only [δ]
    have h1 : min 1 (ε / (sInf A + sInf B + 1)) ≤ ε / (sInf A + sInf B + 1) := min_le_right _ _
    have h2 : 0 < ε / (sInf A + sInf B + 1) := div_pos hε_pos h_den_pos
    linarith
  have hδ_mul_lt : δ * (sInf A + sInf B + 1) < ε := (lt_div_iff₀ h_den_pos).mp hδ_lt_ratio
  obtain ⟨a, ha, ha_lt⟩ : ∃ a ∈ A, a < sInf A + δ := by
    by_contra h_all
    push Not at h_all
    have : sInf A + δ ≤ sInf A := le_csInf hA_ne h_all
    linarith
  obtain ⟨b, hb, hb_lt⟩ : ∃ b ∈ B, b < sInf B + δ := by
    by_contra h_all
    push Not at h_all
    have : sInf B + δ ≤ sInf B := le_csInf hB_ne h_all
    linarith
  have h_prod_lt : a * b < (sInf A + δ) * (sInf B + δ) :=
    mul_lt_mul'' ha_lt hb_lt (hA_nonneg a ha) (hB_nonneg b hb)
  have h_le_ab : sInf (Set.image2 (· * ·) A B) ≤ a * b :=
    csInf_le hAB_bdd ⟨a, ha, b, hb, rfl⟩
  rw [hε_def] at hδ_mul_lt
  nlinarith

/--
Certifies that the premises of `sup_minkowski_mul` and `inf_minkowski_mul` are jointly
satisfiable by non-trivial bounded non-negative intervals `[1, 2]` and `[3, 5]`.
-/
lemma minkowski_mul_witness :
    ∃ (A B : Set ℝ),
      A.Nonempty ∧
      B.Nonempty ∧
      BddAbove A ∧
      BddAbove B ∧
      (∀ a ∈ A, 0 ≤ a) ∧
      (∀ b ∈ B, 0 ≤ b) ∧
      A.Nontrivial ∧
      B.Nontrivial := by
  refine ⟨Set.Icc 1 2, Set.Icc 3 5,
    ⟨1, by norm_num, by norm_num⟩, ⟨3, by norm_num, by norm_num⟩,
    ⟨2, fun _ hx => hx.2⟩, ⟨5, fun _ hx => hx.2⟩,
    fun _ hx => by linarith [hx.1], fun _ hx => by linarith [hx.1],
    ⟨1, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    ⟨3, ⟨by norm_num, by norm_num⟩, 5, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sup_minkowski_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sup_minkowski_add

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.inf_minkowski_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inf_minkowski_add

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.minkowski_add_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms minkowski_add_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sup_minkowski_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sup_minkowski_mul

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.inf_minkowski_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inf_minkowski_mul

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.minkowski_mul_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms minkowski_mul_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
