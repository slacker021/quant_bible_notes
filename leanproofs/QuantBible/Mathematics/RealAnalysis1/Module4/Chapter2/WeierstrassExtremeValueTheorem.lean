-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.WeierstrassGlobalBoundedness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Weierstrass Extreme Value Theorem
# Markdown Proof: [[Proof of the Weierstrass Extreme Value Theorem]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.16
  (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The function `f : K → ℝ` is represented as a total function `f : ℝ → ℝ` constrained to `K`
  via `ContinuousOn f K`.
  Compactness of `K ⊆ ℝ` is represented by `IsCompact K`, and non-emptiness by `K.Nonempty`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- No novel definitions are required; canonical Mathlib types are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a continuous real-valued function on a non-empty compact subset `K ⊆ ℝ` attains its
supremum `sSup (f '' K)` at some point `x_max ∈ K`, reusing `weierstrass_global_boundedness` to
establish boundedness of `f '' K`.
-/
private lemma exists_sup_attained
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_nonempty : K.Nonempty)
    (h_cont : ContinuousOn f K) :
    ∃ x_max ∈ K, (∀ x ∈ K, f x ≤ f x_max) ∧ f x_max = sSup (f '' K) := by
  -- Step 1: Deduce boundedness above of `f '' K` from `weierstrass_global_boundedness`.
  obtain ⟨B, _, hB_bound⟩ := weierstrass_global_boundedness K f h_compact h_cont
  have h_bddAbove : BddAbove (f '' K) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hB_bound x hx)).2
  have h_img_nonempty : (f '' K).Nonempty := h_nonempty.image f
  let M : ℝ := sSup (f '' K)
  -- Step 2: Build a maximizing sequence `x : ℕ → ℝ` in `K` with `M - 1 / (n + 1) < f (x n)`.
  have h_approx : ∀ n : ℕ, ∃ x ∈ K, M - 1 / ((n : ℝ) + 1) < f x := by
    intro n
    have h_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h_lt : M - 1 / ((n : ℝ) + 1) < M := by linarith
    obtain ⟨_, ⟨x, hx_mem, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup h_img_nonempty h_lt
    exact ⟨x, hx_mem, hx_gt⟩
  choose x hx_mem hx_gt using h_approx
  -- Step 3: Extract a convergent subsequence `x ∘ φ → x_max ∈ K` by compactness.
  obtain ⟨x_max, hx_max_mem, φ, hφ_strictMono, hx_subseq⟩ := h_compact.tendsto_subseq hx_mem
  -- Step 4: Apply continuity on `K` at `x_max` to obtain `f (x (φ k)) → f x_max`.
  have h_subseq_within : Tendsto (x ∘ φ) atTop (𝓝[K] x_max) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (x ∘ φ) hx_subseq
      (Eventually.of_forall fun k => hx_mem (φ k))
  have hf_subseq : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f x_max)) :=
    (h_cont.continuousWithinAt hx_max_mem).tendsto.comp h_subseq_within
  -- Step 5: Squeeze `f (x (φ k))` between `M - 1 / (φ k + 1)` and `M` as `k → ∞`.
  have h_inv_zero : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_strictMono.tendsto_atTop
  have h_lower_tendsto : Tendsto (fun k : ℕ => M - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 M) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := M)).sub h_inv_zero
  have h_lower_le : M ≤ f x_max :=
    le_of_tendsto_of_tendsto h_lower_tendsto hf_subseq
      (Eventually.of_forall fun k => le_of_lt (hx_gt (φ k)))
  have h_upper_le : f x_max ≤ M :=
    le_csSup h_bddAbove ⟨x_max, hx_max_mem, rfl⟩
  have h_eq_sup : f x_max = M := le_antisymm h_upper_le h_lower_le
  -- Step 6: Conclude maximality over all of `K`.
  refine ⟨x_max, hx_max_mem, ?_, h_eq_sup⟩
  intro z hz
  rw [h_eq_sup]
  exact le_csSup h_bddAbove ⟨z, hz, rfl⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Weierstrass Extreme Value Theorem: every real-valued function that is continuous
on a non-empty compact subset `K ⊆ ℝ` attains both its global minimum `sInf (f '' K)` and its
global maximum `sSup (f '' K)` at points of `K`.
-/
theorem weierstrass_extreme_value_theorem
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_nonempty : K.Nonempty)
    (h_cont : ContinuousOn f K) :
    ∃ x_min ∈ K, ∃ x_max ∈ K,
      (∀ x ∈ K, f x_min ≤ f x) ∧
      (∀ x ∈ K, f x ≤ f x_max) ∧
      f x_min = sInf (f '' K) ∧
      f x_max = sSup (f '' K) := by
  -- Milestone 1: Attain the supremum directly via `exists_sup_attained`.
  obtain ⟨x_max, hx_max_mem, h_le_max, h_eq_sup⟩ :=
    exists_sup_attained K f h_compact h_nonempty h_cont
  -- Milestone 2: Attain the infimum by applying `exists_sup_attained` to `-f`.
  obtain ⟨x_min, hx_min_mem, h_neg_le, _⟩ :=
    exists_sup_attained K (fun x => -f x) h_compact h_nonempty h_cont.neg
  have h_min_le : ∀ x ∈ K, f x_min ≤ f x := by
    intro x hx
    linarith [h_neg_le x hx]
  -- Milestone 3: Identify `f x_min` with `sInf (f '' K)` using boundedness from below.
  have h_bddBelow : BddBelow (f '' K) := by
    refine ⟨f x_min, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h_min_le x hx
  have h_eq_inf : f x_min = sInf (f '' K) := by
    refine le_antisymm ?_ ?_
    · refine le_csInf (h_nonempty.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact h_min_le x hx
    · exact csInf_le h_bddBelow ⟨x_min, hx_min_mem, rfl⟩
  exact ⟨x_min, hx_min_mem, x_max, hx_max_mem, h_min_le, h_le_max, h_eq_inf, h_eq_sup⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `weierstrass_extreme_value_theorem` are jointly satisfiable by a
non-constant continuous function on a non-empty, nontrivial compact interval.
-/
lemma weierstrass_extreme_value_theorem_witness :
    ∃ (K : Set ℝ) (f : ℝ → ℝ),
      IsCompact K ∧
      K.Nonempty ∧
      ContinuousOn f K ∧
      K.Nontrivial ∧
      (∃ x₁ ∈ K, ∃ x₂ ∈ K, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc (0 : ℝ) 1, id, isCompact_Icc, ?_, continuousOn_id, ?_, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.weierstrass_extreme_value_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_extreme_value_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.weierstrass_extreme_value_theorem_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_extreme_value_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
