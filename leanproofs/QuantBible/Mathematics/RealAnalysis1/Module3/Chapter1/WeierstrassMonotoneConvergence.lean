-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem: Weierstrass Monotone Convergence Phenomenon
# Markdown Proof: [[Proof of Weierstrass Theorem on Monotonic Sequences]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Weierstrass Monotone Convergence Theorem (Theorem 1 — Nondecreasing sequences):
A nondecreasing sequence of real numbers converges to a finite limit if and only if
it is bounded above; moreover, when bounded above, its limit equals `sSup (Set.range x)`.
-/
theorem weierstrass_monotone_nondecreasing
    (x : ℕ → ℝ)
    (h_mono : Monotone x) :
    (∃ s : ℝ, Filter.Tendsto x Filter.atTop (nhds s)) ↔ BddAbove (Set.range x) := by
  constructor
  · -- Necessity: Every convergent nondecreasing sequence is bounded above by its limit.
    rintro ⟨s, h_tendsto⟩
    refine ⟨s, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ge_of_tendsto h_tendsto (Filter.eventually_atTop.mpr ⟨n, fun _ hk => h_mono hk⟩)
  · -- Sufficiency: Use the Least Upper Bound `s := sSup (Set.range x)`.
    intro h_bdd
    let E : Set ℝ := Set.range x
    have h_nonempty : E.Nonempty := Set.range_nonempty x
    let s : ℝ := sSup E
    have h_lub : IsLUB E s := isLUB_csSup h_nonempty h_bdd
    refine ⟨s, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_not_ub : ¬ (s - ε ∈ upperBounds E) := by
      intro h_ub
      have h_le : s ≤ s - ε := h_lub.2 h_ub
      linarith
    simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at h_not_ub
    rcases h_not_ub with ⟨y, ⟨N, rfl⟩, h_gt⟩
    refine ⟨N, fun n hn => ?_⟩
    have h_lower : s - ε < x n := lt_of_lt_of_le h_gt (h_mono hn)
    have h_upper : x n ≤ s := h_lub.1 ⟨n, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/--
Explicit limit identification for Theorem 1: a nondecreasing sequence bounded above
converges to `sSup (Set.range x)`.
-/
theorem weierstrass_monotone_nondecreasing_tendsto_sSup
    (x : ℕ → ℝ)
    (h_mono : Monotone x)
    (h_bdd : BddAbove (Set.range x)) :
    Filter.Tendsto x Filter.atTop (nhds (sSup (Set.range x))) :=
  tendsto_atTop_ciSup h_mono h_bdd

/--
Weierstrass Monotone Convergence Theorem (Theorem 2 — Nonincreasing sequences):
A nonincreasing sequence of real numbers converges to a finite limit if and only if
it is bounded below; moreover, when bounded below, its limit equals `sInf (Set.range x)`.
-/
theorem weierstrass_monotone_nonincreasing
    (x : ℕ → ℝ)
    (h_anti : Antitone x) :
    (∃ m : ℝ, Filter.Tendsto x Filter.atTop (nhds m)) ↔ BddBelow (Set.range x) := by
  constructor
  · -- Necessity: Every convergent nonincreasing sequence is bounded below by its limit.
    rintro ⟨m, h_tendsto⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_of_tendsto h_tendsto (Filter.eventually_atTop.mpr ⟨n, fun _ hk => h_anti hk⟩)
  · -- Sufficiency: Use the Greatest Lower Bound `m := sInf (Set.range x)`.
    intro h_bdd
    let E : Set ℝ := Set.range x
    have h_nonempty : E.Nonempty := Set.range_nonempty x
    let m : ℝ := sInf E
    have h_glb : IsGLB E m := isGLB_csInf h_nonempty h_bdd
    refine ⟨m, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_not_lb : ¬ (m + ε ∈ lowerBounds E) := by
      intro h_lb
      have h_le : m + ε ≤ m := h_glb.2 h_lb
      linarith
    simp only [lowerBounds, Set.mem_ofPred_eq, not_forall, not_le] at h_not_lb
    rcases h_not_lb with ⟨y, ⟨N, rfl⟩, h_lt⟩
    refine ⟨N, fun n hn => ?_⟩
    have h_lower : m ≤ x n := h_glb.1 ⟨n, rfl⟩
    have h_upper : x n < m + ε := lt_of_le_of_lt (h_anti hn) h_lt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/--
Explicit limit identification for Theorem 2: a nonincreasing sequence bounded below
converges to `sInf (Set.range x)`.
-/
theorem weierstrass_monotone_nonincreasing_tendsto_sInf
    (x : ℕ → ℝ)
    (h_anti : Antitone x)
    (h_bdd : BddBelow (Set.range x)) :
    Filter.Tendsto x Filter.atTop (nhds (sInf (Set.range x))) :=
  tendsto_atTop_ciInf h_anti h_bdd

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas

/--
Certifies that the premises of `weierstrass_monotone_nondecreasing` and
`weierstrass_monotone_nondecreasing_tendsto_sSup` are jointly satisfiable
by the strictly increasing bounded sequence `x n = 1 - 1 / (n + 1)`.
-/
lemma weierstrass_monotone_nondecreasing_witness :
    ∃ x : ℕ → ℝ,
      Monotone x ∧
      BddAbove (Set.range x) ∧
      x 0 < x 1 := by
  refine ⟨fun n => 1 - 1 / ((n : ℝ) + 1), ?_, ?_, ?_⟩
  · intro m n hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have h_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le hm_pos h_le
    linarith
  · refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · norm_num

/--
Certifies that the premises of `weierstrass_monotone_nonincreasing` and
`weierstrass_monotone_nonincreasing_tendsto_sInf` are jointly satisfiable
by the strictly decreasing bounded sequence `x n = 1 / (n + 1)`.
-/
lemma weierstrass_monotone_nonincreasing_witness :
    ∃ x : ℕ → ℝ,
      Antitone x ∧
      BddBelow (Set.range x) ∧
      x 1 < x 0 := by
  refine ⟨fun n => 1 / ((n : ℝ) + 1), ?_, ?_, ?_⟩
  · intro m n hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le hm_pos h_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    positivity
  · norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.weierstrass_monotone_nondecreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_monotone_nondecreasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.weierstrass_monotone_nondecreasing_tendsto_sSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_monotone_nondecreasing_tendsto_sSup

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.weierstrass_monotone_nonincreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_monotone_nonincreasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.weierstrass_monotone_nonincreasing_tendsto_sInf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_monotone_nonincreasing_tendsto_sInf

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.weierstrass_monotone_nondecreasing_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_monotone_nondecreasing_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.weierstrass_monotone_nonincreasing_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_monotone_nonincreasing_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
