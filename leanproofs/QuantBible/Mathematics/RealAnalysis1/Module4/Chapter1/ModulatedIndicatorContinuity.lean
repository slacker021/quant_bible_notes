-- Zone 1: Targeted Imports
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1
# Chapter: Module 4, Chapter 1 - Continuity
# Target: Proposition 1 and Proposition 2: Single-Point Continuity of Modulated Indicator
# Markdown Proof: [[Proof of the Single-Point Continuity of Modulated Indicator]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Chapter 4 (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 using the
  explicit epsilon-delta definition of continuity at a point on `ℝ`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the modulated indicator function `f(x) = x · 1_ℚ(x)` on `ℝ`, which equals `x`
when `x` is rational and `0` when `x` is irrational.

**Reference:** Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
Chapter 4, Exercise 4 (modified Dirichlet function), ISBN: `978-0-07-054235-8`.
-/
noncomputable def modulatedIndicator (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Set.range ((↑) : ℚ → ℝ) then x else 0

/--
Verifies that `modulatedIndicator` evaluates to `x` whenever `x` lies in the image of `ℚ` in `ℝ`.
-/
lemma modulated_indicator_of_mem_rat
    {x : ℝ}
    (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) :
    modulatedIndicator x = x := by
  classical
  simp [modulatedIndicator, hx]

/--
Verifies that `modulatedIndicator` evaluates to `0` whenever `x` does not lie in the image of
`ℚ` in `ℝ`.
-/
lemma modulated_indicator_of_not_mem_rat
    {x : ℝ}
    (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) :
    modulatedIndicator x = 0 := by
  classical
  simp [modulatedIndicator, hx]

/--
Verifies that `modulatedIndicator` vanishes at the origin `x = 0`.
-/
lemma modulated_indicator_zero :
    modulatedIndicator 0 = 0 := by
  have h_zero_mem : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, by norm_num⟩
  exact modulated_indicator_of_mem_rat h_zero_mem

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the majorization bound `|modulatedIndicator x| ≤ |x|` for every real number `x`.
-/
private lemma abs_modulated_indicator_le (x : ℝ) :
    |modulatedIndicator x| ≤ |x| := by
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [modulated_indicator_of_mem_rat hx]
  · rw [modulated_indicator_of_not_mem_rat hx, abs_zero]
    exact abs_nonneg x

-- Zone 5: Primary Target Theorems
section Proposition1

/--
Establishes that `modulatedIndicator` is epsilon-delta continuous at the origin `0`.
-/
theorem modulated_indicator_continuous_at_zero :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℝ,
      |x - 0| < δ → |modulatedIndicator x - modulatedIndicator 0| < ε := by
  intro ε hε
  -- Milestone 1: Set the control parameter δ := ε > 0.
  refine ⟨ε, hε, ?_⟩
  intro x hx
  -- Milestone 2: Combine evaluation at 0 and the majorization bound |f(x)| ≤ |x|.
  have h_f0 : modulatedIndicator 0 = 0 := modulated_indicator_zero
  have h_major : |modulatedIndicator x| ≤ |x| := abs_modulated_indicator_le x
  calc
    |modulatedIndicator x - modulatedIndicator 0|
        = |modulatedIndicator x| := by rw [h_f0, sub_zero]
    _ ≤ |x| := h_major
    _ = |x - 0| := by rw [sub_zero]
    _ < ε := hx

end Proposition1

section Proposition2

/--
Establishes that `modulatedIndicator` is not epsilon-delta continuous at any non-zero real
number `a`.
-/
theorem modulated_indicator_not_continuous_at_nonzero
    (a : ℝ)
    (h_nonzero : a ≠ 0) :
    ¬ (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℝ,
      |x - a| < δ → |modulatedIndicator x - modulatedIndicator a| < ε) := by
  intro h_cont
  -- Milestone 1: Fix the error tolerance ε₀ := |a| / 2 > 0.
  have h_abs_pos : 0 < |a| := abs_pos.mpr h_nonzero
  have h_eps_pos : 0 < |a| / 2 := by positivity
  obtain ⟨δ, h_delta_pos, h_delta⟩ := h_cont (|a| / 2) h_eps_pos
  -- Milestone 2: Define the constrained radius δ' := min(δ, |a| / 2) > 0.
  let δ' : ℝ := min δ (|a| / 2)
  have h_delta'_pos : 0 < δ' := lt_min h_delta_pos h_eps_pos
  have h_delta'_le_delta : δ' ≤ δ := min_le_left δ (|a| / 2)
  have h_delta'_le_half : δ' ≤ |a| / 2 := min_le_right δ (|a| / 2)
  -- Milestone 3: Split into rational and irrational cases for a.
  by_cases ha : a ∈ Set.range ((↑) : ℚ → ℝ)
  · -- Case 1: a ∈ ℚ \ {0}. Approximate a by an irrational point ξ ∈ (a, a + δ').
    have h_fa : modulatedIndicator a = a := modulated_indicator_of_mem_rat ha
    obtain ⟨ξ, h_xi_irr, h_a_lt_xi, h_xi_lt⟩ :=
      exists_irrational_btwn (lt_add_of_pos_right a h_delta'_pos)
    have h_xi_not_mem : ξ ∉ Set.range ((↑) : ℚ → ℝ) := h_xi_irr
    have h_fxi : modulatedIndicator ξ = 0 := modulated_indicator_of_not_mem_rat h_xi_not_mem
    have h_dist : |ξ - a| < δ := by
      have h_sub_pos : 0 < ξ - a := sub_pos.mpr h_a_lt_xi
      have h_sub_lt : ξ - a < δ' := by linarith
      rw [abs_of_pos h_sub_pos]
      exact lt_of_lt_of_le h_sub_lt h_delta'_le_delta
    have h_small : |modulatedIndicator ξ - modulatedIndicator a| < |a| / 2 := h_delta ξ h_dist
    have h_large : |a| / 2 < |modulatedIndicator ξ - modulatedIndicator a| := by
      calc
        |a| / 2 < |a| := by linarith
        _ = |0 - a| := by rw [zero_sub, abs_neg]
        _ = |modulatedIndicator ξ - modulatedIndicator a| := by rw [h_fxi, h_fa]
    linarith
  · -- Case 2: a ∈ (ℝ \ ℚ). Approximate a by a rational point r ∈ (a, a + δ').
    have h_fa : modulatedIndicator a = 0 := modulated_indicator_of_not_mem_rat ha
    obtain ⟨q, h_a_lt_q, h_q_lt⟩ := exists_rat_btwn (lt_add_of_pos_right a h_delta'_pos)
    let r : ℝ := (q : ℝ)
    have h_r_mem : r ∈ Set.range ((↑) : ℚ → ℝ) := ⟨q, rfl⟩
    have h_fr : modulatedIndicator r = r := modulated_indicator_of_mem_rat h_r_mem
    have h_sub_pos : 0 < r - a := sub_pos.mpr h_a_lt_q
    have h_sub_lt_delta' : r - a < δ' := by linarith
    have h_abs_sub_lt : |r - a| < δ' := by
      rw [abs_of_pos h_sub_pos]
      exact h_sub_lt_delta'
    have h_dist : |r - a| < δ := lt_of_lt_of_le h_abs_sub_lt h_delta'_le_delta
    have h_small : |modulatedIndicator r - modulatedIndicator a| < |a| / 2 := h_delta r h_dist
    have h_rev_tri : |a| - |r - a| ≤ |r| := by
      have h_tri : |a| ≤ |a + (r - a)| + |-(r - a)| := by
        simpa [add_assoc] using abs_add_le (a + (r - a)) (-(r - a))
      have h_eq : a + (r - a) = r := by ring
      rw [h_eq, abs_neg] at h_tri
      linarith
    have h_large : |a| / 2 < |modulatedIndicator r - modulatedIndicator a| := by
      calc
        |a| / 2 = |a| - |a| / 2 := by ring
        _ ≤ |a| - δ' := by linarith
        _ < |a| - |r - a| := by linarith
        _ ≤ |r| := h_rev_tri
        _ = |r - 0| := by rw [sub_zero]
        _ = |modulatedIndicator r - modulatedIndicator a| := by rw [h_fr, h_fa]
    linarith

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premise of `modulated_indicator_not_continuous_at_nonzero` is satisfiable
and that `modulatedIndicator` is non-constant on `ℝ`.
-/
lemma modulated_indicator_witness :
    ∃ a : ℝ, a ≠ 0 ∧ ∃ x₁ x₂ : ℝ, modulatedIndicator x₁ ≠ modulatedIndicator x₂ := by
  refine ⟨1, by norm_num, 0, 1, ?_⟩
  have h0 : modulatedIndicator 0 = 0 := modulated_indicator_zero
  have h1 : modulatedIndicator 1 = 1 :=
    modulated_indicator_of_mem_rat ⟨1, by norm_num⟩
  rw [h0, h1]
  norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.modulated_indicator_of_mem_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulated_indicator_of_mem_rat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.modulated_indicator_of_not_mem_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulated_indicator_of_not_mem_rat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.modulated_indicator_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulated_indicator_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.modulated_indicator_continuous_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulated_indicator_continuous_at_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.modulated_indicator_not_continuous_at_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulated_indicator_not_continuous_at_nonzero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.modulated_indicator_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulated_indicator_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
