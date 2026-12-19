-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1
# Chapter: Module 4 - Continuity, Chapter 1
# Target: Propositions 1 and 2: Total Discontinuity of the Dirichlet Function
# Markdown Proof: [[Proof of the Total Discontinuity of the Dirichlet Function]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Chapter 4, Example 4.10 (ISBN 978-0-07-054235-8)
# Signature Fidelity Note: Every statement mirrors the Markdown proof 1-to-1 over `ℝ`.
  Additional Lean-only technical typeclasses: None. Decidability of membership in
  `Set.range ((↑) : ℚ → ℝ)` is introduced locally inside `noncomputable def dirichlet`
  and inside individual tactic blocks rather than via global `open Classical`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the Dirichlet indicator function of the rational numbers on `ℝ`,
returning `1` at rational inputs and `0` at irrational inputs.

**Reference:** Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
Chapter 4, Example 4.10, ISBN: `978-0-07-054235-8`.
-/
noncomputable def dirichlet (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0

/--
Verifies that `dirichlet` evaluates to `1` on every real number in the range of `ℚ → ℝ`.
-/
lemma dirichlet_of_mem_rat {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) :
    dirichlet x = 1 := by
  classical
  simp [dirichlet, hx]

/--
Verifies that `dirichlet` evaluates to `1` on every cast rational number.
-/
lemma dirichlet_of_rat (q : ℚ) : dirichlet (q : ℝ) = 1 :=
  dirichlet_of_mem_rat ⟨q, rfl⟩

/--
Verifies that `dirichlet` evaluates to `0` on every irrational real number.
-/
lemma dirichlet_of_irrational {x : ℝ} (hx : Irrational x) : dirichlet x = 0 := by
  classical
  have h_not_mem : x ∉ Set.range ((↑) : ℚ → ℝ) := hx
  simp [dirichlet, h_not_mem]

/--
Verifies that the image of `dirichlet` is contained in the two-point set `{0, 1}`.
-/
lemma dirichlet_mem_pair (x : ℝ) : dirichlet x = 0 ∨ dirichlet x = 1 := by
  classical
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · exact Or.inr (dirichlet_of_mem_rat hx)
  · exact Or.inl (dirichlet_of_irrational hx)

/--
Verifies that `dirichlet` is uniformly bounded between `0` and `1`.
-/
lemma dirichlet_bounded (x : ℝ) : 0 ≤ dirichlet x ∧ dirichlet x ≤ 1 := by
  rcases dirichlet_mem_pair x with h0 | h1
  · simp [h0]
  · simp [h1]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the reciprocal sequence `n ↦ 1 / (n + 1)` is strictly positive for all `n : ℕ`.
-/
private lemma one_div_nat_succ_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
  positivity

/--
Establishes that `n ↦ 1 / (n + 1)` converges to `0` as `n → ∞`.
-/
private lemma tendsto_one_div_succ_zero :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h_gt : 1 / ε < (n : ℝ) + 1 := by
    have h_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h_lt : 1 / ((n : ℝ) + 1) < ε := (div_lt_iff₀ h_pos).mpr <| by
    have := (div_lt_iff₀ hε).mp h_gt
    linarith
  simpa [Real.dist_eq, abs_of_pos h_pos] using h_lt

/--
Establishes that `n ↦ a + 1 / (n + 1)` converges to `a` as `n → ∞`.
-/
private lemma tendsto_add_one_div_succ (a : ℝ) :
    Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
  simpa using tendsto_const_nhds.add tendsto_one_div_succ_zero

/--
Establishes that `n ↦ a - 1 / (n + 1)` converges to `a` as `n → ∞`.
-/
private lemma tendsto_sub_one_div_succ (a : ℝ) :
    Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
  simpa using tendsto_const_nhds.sub tendsto_one_div_succ_zero

/--
Constructs a rational sequence converging strictly from the right to `a`.
-/
private lemma exists_rat_seq_tendsto_nhdsWithin_Ioi (a : ℝ) :
    ∃ r : ℕ → ℝ,
      Tendsto r atTop (𝓝[>] a) ∧
      ∀ n : ℕ, dirichlet (r n) = 1 := by
  have h_ex : ∀ n : ℕ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < a + 1 / ((n : ℝ) + 1) := by
    intro n
    have h_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_nat_succ_pos n
    exact exists_rat_btwn (by linarith)
  choose q hq_left hq_right using h_ex
  let r : ℕ → ℝ := fun n => (q n : ℝ)
  have h_tendsto : Tendsto r atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (tendsto_add_one_div_succ a)
      (fun n => le_of_lt (hq_left n))
      (fun n => le_of_lt (hq_right n))
  have h_within : Tendsto r atTop (𝓝[>] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r h_tendsto
      (Eventually.of_forall fun n => hq_left n)
  exact ⟨r, h_within, fun n => dirichlet_of_rat (q n)⟩

/--
Constructs an irrational sequence converging strictly from the right to `a`.
-/
private lemma exists_irrational_seq_tendsto_nhdsWithin_Ioi (a : ℝ) :
    ∃ ξ : ℕ → ℝ,
      Tendsto ξ atTop (𝓝[>] a) ∧
      ∀ n : ℕ, dirichlet (ξ n) = 0 := by
  have h_ex : ∀ n : ℕ, ∃ x : ℝ, Irrational x ∧ a < x ∧ x < a + 1 / ((n : ℝ) + 1) := by
    intro n
    have h_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_nat_succ_pos n
    exact exists_irrational_btwn (by linarith)
  choose ξ hξ_irr hξ_left hξ_right using h_ex
  have h_tendsto : Tendsto ξ atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (tendsto_add_one_div_succ a)
      (fun n => le_of_lt (hξ_left n))
      (fun n => le_of_lt (hξ_right n))
  have h_within : Tendsto ξ atTop (𝓝[>] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ξ h_tendsto
      (Eventually.of_forall fun n => hξ_left n)
  exact ⟨ξ, h_within, fun n => dirichlet_of_irrational (hξ_irr n)⟩

/--
Constructs a rational sequence converging strictly from the left to `a`.
-/
private lemma exists_rat_seq_tendsto_nhdsWithin_Iio (a : ℝ) :
    ∃ r : ℕ → ℝ,
      Tendsto r atTop (𝓝[<] a) ∧
      ∀ n : ℕ, dirichlet (r n) = 1 := by
  have h_ex : ∀ n : ℕ, ∃ q : ℚ, a - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < a := by
    intro n
    have h_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_nat_succ_pos n
    exact exists_rat_btwn (by linarith)
  choose q hq_left hq_right using h_ex
  let r : ℕ → ℝ := fun n => (q n : ℝ)
  have h_tendsto : Tendsto r atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_sub_one_div_succ a)
      tendsto_const_nhds
      (fun n => le_of_lt (hq_left n))
      (fun n => le_of_lt (hq_right n))
  have h_within : Tendsto r atTop (𝓝[<] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r h_tendsto
      (Eventually.of_forall fun n => hq_right n)
  exact ⟨r, h_within, fun n => dirichlet_of_rat (q n)⟩

/--
Constructs an irrational sequence converging strictly from the left to `a`.
-/
private lemma exists_irrational_seq_tendsto_nhdsWithin_Iio (a : ℝ) :
    ∃ ξ : ℕ → ℝ,
      Tendsto ξ atTop (𝓝[<] a) ∧
      ∀ n : ℕ, dirichlet (ξ n) = 0 := by
  have h_ex : ∀ n : ℕ, ∃ x : ℝ, Irrational x ∧ a - 1 / ((n : ℝ) + 1) < x ∧ x < a := by
    intro n
    have h_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_nat_succ_pos n
    exact exists_irrational_btwn (by linarith)
  choose ξ hξ_irr hξ_left hξ_right using h_ex
  have h_tendsto : Tendsto ξ atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_sub_one_div_succ a)
      tendsto_const_nhds
      (fun n => le_of_lt (hξ_left n))
      (fun n => le_of_lt (hξ_right n))
  have h_within : Tendsto ξ atTop (𝓝[<] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ξ h_tendsto
      (Eventually.of_forall fun n => hξ_right n)
  exact ⟨ξ, h_within, fun n => dirichlet_of_irrational (hξ_irr n)⟩

-- Zone 5: Primary Target Theorems
section Proposition1

/--
Establishes the exact negation of the Cauchy metric continuity criterion for
`dirichlet` at an arbitrary real point `a` with tolerance `ε₀ = 1 / 2`.
-/
theorem dirichlet_not_continuousAt_cauchy (a : ℝ) :
    ∃ ε₀ > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ x : ℝ, |x - a| < δ ∧ ε₀ ≤ |dirichlet x - dirichlet a| := by
  classical
  refine ⟨(1 : ℝ) / 2, by norm_num, ?_⟩
  intro δ hδ
  by_cases ha : a ∈ Set.range ((↑) : ℚ → ℝ)
  · -- Case 1: `a` is rational, so select an irrational point `ξ ∈ (a - δ, a + δ)`.
    have h_fa : dirichlet a = 1 := dirichlet_of_mem_rat ha
    obtain ⟨ξ, hξ_irr, hξ_gt, hξ_lt⟩ :=
      exists_irrational_btwn (x := a - δ) (y := a + δ) (by linarith)
    have h_fξ : dirichlet ξ = 0 := dirichlet_of_irrational hξ_irr
    refine ⟨ξ, ?_, ?_⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [h_fξ, h_fa]
      norm_num
  · -- Case 2: `a` is irrational, so select a rational point `r ∈ (a - δ, a + δ)`.
    have h_fa : dirichlet a = 0 := dirichlet_of_irrational ha
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (x := a - δ) (y := a + δ) (by linarith)
    have h_fq : dirichlet (q : ℝ) = 1 := dirichlet_of_rat q
    refine ⟨(q : ℝ), ?_, ?_⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [h_fq, h_fa]
      norm_num

/--
Establishes that `dirichlet` is not continuous at any given real point `a`.
-/
theorem dirichlet_not_continuousAt (a : ℝ) : ¬ ContinuousAt dirichlet a := by
  intro h_cont
  obtain ⟨ε₀, hε₀, h_bad⟩ := dirichlet_not_continuousAt_cauchy a
  rw [Metric.continuousAt_iff] at h_cont
  obtain ⟨δ, hδ, h_close⟩ := h_cont ε₀ hε₀
  obtain ⟨x, hx_dist, hx_jump⟩ := h_bad δ hδ
  have h_lt : |dirichlet x - dirichlet a| < ε₀ := by
    have h_step := h_close (x := x) (by simpa [Real.dist_eq] using hx_dist)
    simpa [Real.dist_eq] using h_step
  linarith

/--
Establishes that `dirichlet` is discontinuous at every point of `ℝ`.
-/
theorem dirichlet_discontinuous_everywhere : ∀ a : ℝ, ¬ ContinuousAt dirichlet a :=
  dirichlet_not_continuousAt

end Proposition1

section Proposition2

/--
Establishes that the finite right-hand limit of `dirichlet` does not exist at any `a : ℝ`.
-/
theorem dirichlet_no_right_limit (a : ℝ) :
    ¬ ∃ L : ℝ, Tendsto dirichlet (𝓝[>] a) (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨r, hr_tendsto, hr_val⟩ := exists_rat_seq_tendsto_nhdsWithin_Ioi a
  obtain ⟨ξ, hξ_tendsto, hξ_val⟩ := exists_irrational_seq_tendsto_nhdsWithin_Ioi a
  have hL_one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 L) := by
    have h_comp : Tendsto (fun n : ℕ => dirichlet (r n)) atTop (𝓝 L) := hL.comp hr_tendsto
    simpa [hr_val] using h_comp
  have hL_zero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := by
    have h_comp : Tendsto (fun n : ℕ => dirichlet (ξ n)) atTop (𝓝 L) := hL.comp hξ_tendsto
    simpa [hξ_val] using h_comp
  have h_eq_one : L = 1 := tendsto_nhds_unique hL_one tendsto_const_nhds
  have h_eq_zero : L = 0 := tendsto_nhds_unique hL_zero tendsto_const_nhds
  linarith

/--
Establishes that the finite left-hand limit of `dirichlet` does not exist at any `a : ℝ`.
-/
theorem dirichlet_no_left_limit (a : ℝ) :
    ¬ ∃ L : ℝ, Tendsto dirichlet (𝓝[<] a) (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨r, hr_tendsto, hr_val⟩ := exists_rat_seq_tendsto_nhdsWithin_Iio a
  obtain ⟨ξ, hξ_tendsto, hξ_val⟩ := exists_irrational_seq_tendsto_nhdsWithin_Iio a
  have hL_one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 L) := by
    have h_comp : Tendsto (fun n : ℕ => dirichlet (r n)) atTop (𝓝 L) := hL.comp hr_tendsto
    simpa [hr_val] using h_comp
  have hL_zero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := by
    have h_comp : Tendsto (fun n : ℕ => dirichlet (ξ n)) atTop (𝓝 L) := hL.comp hξ_tendsto
    simpa [hξ_val] using h_comp
  have h_eq_one : L = 1 := tendsto_nhds_unique hL_one tendsto_const_nhds
  have h_eq_zero : L = 0 := tendsto_nhds_unique hL_zero tendsto_const_nhds
  linarith

/--
Establishes that `dirichlet` cannot diverge to `+∞` or `-∞` from the right at any `a : ℝ`,
because its values lie in `[0, 1]`.
-/
theorem dirichlet_no_right_infinite_limit (a : ℝ) :
    ¬ Tendsto dirichlet (𝓝[>] a) atTop ∧ ¬ Tendsto dirichlet (𝓝[>] a) atBot := by
  constructor
  · intro h_top
    have h_ev : ∀ᶠ x in 𝓝[>] a, (2 : ℝ) ≤ dirichlet x :=
      (tendsto_atTop.mp h_top) 2
    obtain ⟨x, hx⟩ := h_ev.exists
    linarith [(dirichlet_bounded x).2]
  · intro h_bot
    have h_ev : ∀ᶠ x in 𝓝[>] a, dirichlet x ≤ (-1 : ℝ) :=
      (tendsto_atBot.mp h_bot) (-1)
    obtain ⟨x, hx⟩ := h_ev.exists
    linarith [(dirichlet_bounded x).1]

/--
Establishes that `dirichlet` cannot diverge to `+∞` or `-∞` from the left at any `a : ℝ`,
because its values lie in `[0, 1]`.
-/
theorem dirichlet_no_left_infinite_limit (a : ℝ) :
    ¬ Tendsto dirichlet (𝓝[<] a) atTop ∧ ¬ Tendsto dirichlet (𝓝[<] a) atBot := by
  constructor
  · intro h_top
    have h_ev : ∀ᶠ x in 𝓝[<] a, (2 : ℝ) ≤ dirichlet x :=
      (tendsto_atTop.mp h_top) 2
    obtain ⟨x, hx⟩ := h_ev.exists
    linarith [(dirichlet_bounded x).2]
  · intro h_bot
    have h_ev : ∀ᶠ x in 𝓝[<] a, dirichlet x ≤ (-1 : ℝ) :=
      (tendsto_atBot.mp h_bot) (-1)
    obtain ⟨x, hx⟩ := h_ev.exists
    linarith [(dirichlet_bounded x).1]

/--
Establishes that every real number is an essential discontinuity of the second kind
for `dirichlet`: the function is discontinuous and neither one-sided finite limit exists.
-/
theorem dirichlet_essential_discontinuity_everywhere (a : ℝ) :
    ¬ ContinuousAt dirichlet a ∧
    (¬ ∃ L : ℝ, Tendsto dirichlet (𝓝[>] a) (𝓝 L)) ∧
    (¬ ∃ L : ℝ, Tendsto dirichlet (𝓝[<] a) (𝓝 L)) :=
  ⟨dirichlet_not_continuousAt a, dirichlet_no_right_limit a, dirichlet_no_left_limit a⟩

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Provides a concrete witness at `a = 0` certifying non-degeneracy of `dirichlet`
and confirming total discontinuity and non-existence of both one-sided limits.
-/
lemma dirichlet_discontinuity_witness_zero :
    dirichlet (0 : ℝ) = 1 ∧
    ¬ ContinuousAt dirichlet (0 : ℝ) ∧
    (¬ ∃ L : ℝ, Tendsto dirichlet (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
    (¬ ∃ L : ℝ, Tendsto dirichlet (𝓝[<] (0 : ℝ)) (𝓝 L)) ∧
    (∃ x₁ x₂ : ℝ, dirichlet x₁ ≠ dirichlet x₂) := by
  refine ⟨?_, dirichlet_not_continuousAt 0, dirichlet_no_right_limit 0,
    dirichlet_no_left_limit 0, ?_⟩
  · simpa using dirichlet_of_rat (0 : ℚ)
  · obtain ⟨ξ, hξ_irr, _, _⟩ := exists_irrational_btwn (x := (0 : ℝ)) (y := (1 : ℝ)) (by norm_num)
    refine ⟨0, ξ, ?_⟩
    rw [show dirichlet (0 : ℝ) = 1 by simpa using dirichlet_of_rat (0 : ℚ),
      dirichlet_of_irrational hξ_irr]
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_of_mem_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_of_mem_rat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_of_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_of_rat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_of_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_of_irrational

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_mem_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_mem_pair

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_bounded

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_not_continuousAt_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_not_continuousAt_cauchy

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_not_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_not_continuousAt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_discontinuous_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_discontinuous_everywhere

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_no_right_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_no_right_limit

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_no_left_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_no_left_limit

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_no_right_infinite_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_no_right_infinite_limit

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_no_left_infinite_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_no_left_infinite_limit

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_essential_discontinuity_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_essential_discontinuity_everywhere

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.dirichlet_discontinuity_witness_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_discontinuity_witness_zero

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
