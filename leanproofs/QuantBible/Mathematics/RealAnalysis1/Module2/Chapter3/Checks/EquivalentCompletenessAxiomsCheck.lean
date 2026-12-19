import Aesop
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IrrationalityOfSqrtTwo
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.EquivalentCompletenessAxioms

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.EquivalentCompletenessAxioms
# Markdown Proof: [[Proof that Different Axioms Can be Used]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Certifies that `ℚ` satisfies the Principle of Archimedes.
-/
lemma archimedesProp_rat : ArchimedesProp ℚ :=
  fun x => exists_nat_gt x

/--
Demonstrates that `ℚ` fails the Least Upper Bound Principle: the bounded-above non-empty set
`{ q : ℚ | q ^ 2 < 2 }` possesses no least upper bound in `ℚ`.
-/
lemma rat_not_lub : ¬ LeastUpperBoundProp ℚ := by
  intro h_lub
  let X : Set ℚ := { q : ℚ | q ^ 2 < 2 }
  have hX_ne : X.Nonempty := ⟨0, show (0 : ℚ) ^ 2 < 2 by norm_num⟩
  have hX_bdd : BddAbove X := by
    refine ⟨2, fun q hq => ?_⟩
    by_contra h_gt
    have hq_gt : 2 < q := lt_of_not_ge h_gt
    have hq_sq : 4 < q ^ 2 := by nlinarith
    have : q ^ 2 < 2 := hq
    linarith
  obtain ⟨s, hs_ub, hs_least⟩ := h_lub X hX_ne hX_bdd
  have hs_ge_one : 1 ≤ s := hs_ub (by norm_num : (1 : ℚ) ^ 2 < 2)
  have hs_pos : 0 < s := by linarith
  have hs_ne_sq : s ^ 2 ≠ 2 := by
    intro h_eq
    have h_real : ((s : ℝ)) ^ 2 = 2 := by exact_mod_cast h_eq
    have h_sqrt : ((s : ℝ)) = Real.sqrt 2 := by
      rw [← h_real, Real.sqrt_sq (by exact_mod_cast le_of_lt hs_pos)]
    exact QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sqrt_two_irrational ⟨s, h_sqrt⟩
  rcases lt_or_gt_of_ne hs_ne_sq with h_lt | h_gt
  · -- Case `s ^ 2 < 2`: construct `t > s` with `t ^ 2 < 2`.
    let t : ℚ := s + (2 - s ^ 2) / (2 * s + 2)
    have ht_gt : s < t := by
      have h_num : 0 < 2 - s ^ 2 := sub_pos.mpr h_lt
      have h_den : 0 < 2 * s + 2 := by linarith
      have h_frac : 0 < (2 - s ^ 2) / (2 * s + 2) := div_pos h_num h_den
      dsimp [t]
      linarith
    have ht_mem : t ∈ X := by
      change t ^ 2 < 2
      have h_den_pos : 0 < 2 * s + 2 := by linarith
      have h_id : 2 - t ^ 2 =
          ((2 - s ^ 2) * (s ^ 2 + 4 * s + 2)) / (2 * s + 2) ^ 2 := by
        dsimp [t]
        field_simp
        ring
      have h_num_pos : 0 < (2 - s ^ 2) * (s ^ 2 + 4 * s + 2) := by
        have h1 : 0 < 2 - s ^ 2 := sub_pos.mpr h_lt
        have h2 : 0 < s ^ 2 + 4 * s + 2 := by nlinarith
        exact mul_pos h1 h2
      have h_den_sq_pos : 0 < (2 * s + 2) ^ 2 := sq_pos_of_pos h_den_pos
      have h_sub_pos : 0 < 2 - t ^ 2 := by
        rw [h_id]
        exact div_pos h_num_pos h_den_sq_pos
      linarith
    have ht_le : t ≤ s := hs_ub ht_mem
    linarith
  · -- Case `s ^ 2 > 2`: construct `t < s` that is still an upper bound of `X`.
    let t : ℚ := s - (s ^ 2 - 2) / (2 * s)
    have ht_lt : t < s := by
      have h_num : 0 < s ^ 2 - 2 := sub_pos.mpr h_gt
      have h_den : 0 < 2 * s := by linarith
      have h_frac : 0 < (s ^ 2 - 2) / (2 * s) := div_pos h_num h_den
      dsimp [t]
      linarith
    have ht_pos : 0 < t := by
      have h_id : t = (s ^ 2 + 2) / (2 * s) := by
        dsimp [t]
        field_simp
        ring
      rw [h_id]
      exact div_pos (by nlinarith) (by linarith)
    have ht_sq : 2 < t ^ 2 := by
      have h_id : t ^ 2 - 2 = (s ^ 2 - 2) ^ 2 / (4 * s ^ 2) := by
        dsimp [t]
        field_simp
        ring
      have h_pos_diff : 0 < t ^ 2 - 2 := by
        rw [h_id]
        exact div_pos (sq_pos_of_pos (sub_pos.mpr h_gt)) (by nlinarith)
      linarith
    have ht_ub : t ∈ upperBounds X := by
      intro q hq
      by_contra h_q_gt
      have h_tq : t < q := lt_of_not_ge h_q_gt
      have h_sq_lt : t ^ 2 < q ^ 2 := by nlinarith
      have : q ^ 2 < 2 := hq
      linarith
    have hs_le_t : s ≤ t := hs_least ht_ub
    linarith

/--
Demonstrates that dropping the Cauchy-Cantor hypothesis from Proposition 1 admits `ℚ`, which
satisfies the Principle of Archimedes while failing both Cauchy-Cantor and LUB.
-/
lemma archimedes_without_cauchy_cantor_counterexample :
    ArchimedesProp ℚ ∧ ¬ CauchyCantorProp ℚ :=
  ⟨archimedesProp_rat, fun h_cc =>
    rat_not_lub (cauchy_cantor_archimedes_implies_lub h_cc archimedesProp_rat)⟩

/--
Demonstrates that `ℚ` satisfies the Principle of Archimedes while failing the
Bolzano-Weierstrass Principle (confirming that `BolzanoWeierstrassProp` is non-trivial).
-/
lemma archimedes_without_bolzano_weierstrass_counterexample :
    ArchimedesProp ℚ ∧ ¬ BolzanoWeierstrassProp ℚ :=
  ⟨archimedesProp_rat, fun h_bw =>
    rat_not_lub (bolzano_weierstrass_implies_lub h_bw)⟩

/--
Demonstrates that `ℚ` satisfies the Principle of Archimedes while failing the
Borel-Lebesgue Finite Covering Principle.
-/
lemma archimedes_without_borel_lebesgue_counterexample :
    ArchimedesProp ℚ ∧ ¬ BorelLebesgueProp ℚ :=
  ⟨archimedesProp_rat, fun h_bl =>
    rat_not_lub (borel_lebesgue_implies_lub h_bl)⟩

/--
Demonstrates that `ℚ` satisfies the Principle of Archimedes while failing the
Greatest Lower Bound Principle.
-/
lemma archimedes_without_glb_counterexample :
    ArchimedesProp ℚ ∧ ¬ GreatestLowerBoundProp ℚ :=
  ⟨archimedesProp_rat, fun h_glb =>
    rat_not_lub (glb_implies_lub h_glb)⟩

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_cc : CauchyCantorProp F)
    (h_arch : ArchimedesProp F) : True := by
  have _ := h_cc
  have _ := h_arch
  fail_if_success (have _ : ¬ LeastUpperBoundProp F := by aesop)
  fail_if_success (have _ : ¬ LeastUpperBoundProp F := by linarith)
  trivial

example
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_bw : BolzanoWeierstrassProp F) : True := by
  have _ := h_bw
  fail_if_success (have _ : ¬ LeastUpperBoundProp F := by aesop)
  fail_if_success (have _ : ¬ LeastUpperBoundProp F := by linarith)
  trivial

example
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_bl : BorelLebesgueProp F) : True := by
  have _ := h_bl
  fail_if_success (have _ : ¬ LeastUpperBoundProp F := by aesop)
  fail_if_success (have _ : ¬ LeastUpperBoundProp F := by linarith)
  trivial

example
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_glb : GreatestLowerBoundProp F) : True := by
  have _ := h_glb
  fail_if_success (have _ : ¬ LeastUpperBoundProp F := by aesop)
  fail_if_success (have _ : ¬ LeastUpperBoundProp F := by linarith)
  trivial

example
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_lub : LeastUpperBoundProp F) : True := by
  have _ := h_lub
  fail_if_success (have _ : ¬ OrderCompletenessProp F := by aesop)
  fail_if_success (have _ : ¬ OrderCompletenessProp F := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.archimedesProp_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms archimedesProp_rat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.rat_not_lub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_not_lub

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.archimedes_without_cauchy_cantor_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms archimedes_without_cauchy_cantor_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.archimedes_without_bolzano_weierstrass_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms archimedes_without_bolzano_weierstrass_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.archimedes_without_borel_lebesgue_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms archimedes_without_borel_lebesgue_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.archimedes_without_glb_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms archimedes_without_glb_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks
