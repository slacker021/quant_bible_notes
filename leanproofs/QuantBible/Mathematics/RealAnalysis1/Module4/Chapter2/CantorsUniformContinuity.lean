-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Cantor's Uniform Continuity Theorem
# Markdown Proof: [[Proof of Cantor's Uniform Continuity Theorem]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Theorem 9.9.15;
  Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.19 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The function `f : K → ℝ` is represented as a total function `f : ℝ → ℝ` constrained to `K`.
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
Establishes that the reciprocal sequence `k ↦ 1 / (k + 1 : ℝ)` tends to `0` as `k → ∞`.
-/
private lemma tendsto_one_div_add_one :
    Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [abs_of_pos (div_pos one_pos hk_pos)]
  have h_gt : 1 / ε < (k : ℝ) + 1 := by
    have hk_ge : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have h_mul : 1 < ((k : ℝ) + 1) * ε := by
    have := mul_lt_mul_of_pos_right h_gt hε_pos
    field_simp [ne_of_gt hε_pos] at this
    linarith
  exact (div_lt_iff₀ hk_pos).mpr (by linarith)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Cantor's uniform continuity theorem: every real-valued function `f : ℝ → ℝ` that is
continuous on a compact subset `K ⊆ ℝ` is uniformly continuous on `K`.
-/
theorem cantors_uniform_continuity
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_cont : ContinuousOn f K) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₁ ∈ K, ∀ x₂ ∈ K, |x₁ - x₂| < δ → |f x₁ - f x₂| < ε := by
  -- Proof by contradiction, mirroring the sequential compactness argument in the Markdown proof.
  by_contra h_not_uc
  push Not at h_not_uc
  -- Milestone 1: Extract an error tolerance `ε₀ > 0` witnessing failure of uniform continuity.
  obtain ⟨ε₀, hε₀_pos, h_bad⟩ := h_not_uc
  -- Milestone 2: For each `n : ℕ`, set `δ_n := 1 / (n + 1)` and select witness pairs `x_n, y_n ∈ K`.
  have h_pairs : ∀ n : ℕ, ∃ x ∈ K, ∃ y ∈ K,
      |x - y| < (1 : ℝ) / ((n : ℝ) + 1) ∧ ε₀ ≤ |f x - f y| := by
    intro n
    have hδ_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    exact h_bad ((1 : ℝ) / ((n : ℝ) + 1)) hδ_pos
  choose x hx_K y hy_K h_dist h_sep using h_pairs
  -- Milestone 3: By sequential compactness of `K`, extract a convergent subsequence `x_{φ(k)} → x₀ ∈ K`.
  obtain ⟨x₀, hx₀_K, φ, hφ_mono, hx_tendsto⟩ := h_compact.tendsto_subseq hx_K
  -- Milestone 4: Deduce that `y_{φ(k)} → x₀` using the triangle inequality and `1/(φ(k)+1) ≤ 1/(k+1)`.
  have hy_tendsto : Tendsto (y ∘ φ) atTop (nhds x₀) := by
    rw [Metric.tendsto_atTop]
    intro η hη_pos
    have h_inv_ev : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / ((k : ℝ) + 1) < η / 2 :=
      tendsto_one_div_add_one.eventually (gt_mem_nhds (by linarith))
    have hx_ev : ∀ᶠ k : ℕ in atTop, |x (φ k) - x₀| < η / 2 := by
      have := (Metric.tendsto_atTop.mp hx_tendsto) (η / 2) (by linarith)
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := this
      refine ⟨N, fun k hk => ?_⟩
      simpa [Real.dist_eq, Function.comp_apply] using hN k hk
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_inv_ev.and hx_ev)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨h_inv_k, hx_k⟩ := hN k hk
    have hk_le_φ : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      have h_id : k ≤ φ k := hφ_mono.id_le k
      have h_cast : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr h_id
      linarith
    have h_inv_φ : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk_le_φ
    have h_yx : |y (φ k) - x (φ k)| < (1 : ℝ) / ((φ k : ℝ) + 1) := by
      rw [abs_sub_comm]
      exact h_dist (φ k)
    rw [Real.dist_eq, Function.comp_apply]
    calc
      |y (φ k) - x₀|
          = |(y (φ k) - x (φ k)) + (x (φ k) - x₀)| := by ring_nf
      _ ≤ |y (φ k) - x (φ k)| + |x (φ k) - x₀| := abs_add_le _ _
      _ < (1 : ℝ) / ((φ k : ℝ) + 1) + |x (φ k) - x₀| := by linarith
      _ ≤ (1 : ℝ) / ((k : ℝ) + 1) + |x (φ k) - x₀| := by linarith
      _ < η / 2 + η / 2 := by linarith
      _ = η := by ring
  -- Milestone 5: Apply continuity of `f` at `x₀` along both subsequences converging within `K`.
  have hx_within : Tendsto (x ∘ φ) atTop (nhdsWithin x₀ K) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tendsto
      (Eventually.of_forall fun k => hx_K (φ k))
  have hy_within : Tendsto (y ∘ φ) atTop (nhdsWithin x₀ K) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tendsto
      (Eventually.of_forall fun k => hy_K (φ k))
  have hfx_tendsto : Tendsto (fun k => f (x (φ k))) atTop (nhds (f x₀)) :=
    (h_cont.continuousWithinAt hx₀_K).tendsto.comp hx_within
  have hfy_tendsto : Tendsto (fun k => f (y (φ k))) atTop (nhds (f x₀)) :=
    (h_cont.continuousWithinAt hx₀_K).tendsto.comp hy_within
  -- Milestone 6: Take the limit of the absolute difference and contradict `ε₀ > 0`.
  have h_diff_tendsto : Tendsto (fun k => |f (x (φ k)) - f (y (φ k))|) atTop (nhds 0) := by
    have h_sub : Tendsto (fun k => f (x (φ k)) - f (y (φ k))) atTop (nhds (f x₀ - f x₀)) :=
      hfx_tendsto.sub hfy_tendsto
    simpa [sub_self, abs_zero] using h_sub.abs
  have h_le_zero : ε₀ ≤ 0 :=
    ge_of_tendsto h_diff_tendsto (Eventually.of_forall fun k => h_sep (φ k))
  linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `cantors_uniform_continuity` are jointly satisfiable by the
non-constant identity function on the non-empty compact interval `[0, 1]`.
-/
lemma cantors_uniform_continuity_witness :
    ∃ (K : Set ℝ) (f : ℝ → ℝ),
      IsCompact K ∧
      ContinuousOn f K ∧
      K.Nonempty ∧
      (∃ x₁ ∈ K, ∃ x₂ ∈ K, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc 0 1, id, isCompact_Icc, continuousOn_id, ?_, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.cantors_uniform_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cantors_uniform_continuity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.cantors_uniform_continuity_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cantors_uniform_continuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
