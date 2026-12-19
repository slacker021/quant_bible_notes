-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Weierstrass Global Boundedness Theorem
# Markdown Proof: [[Proof of the Weierstrass Global Boundedness Theorem]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.15
  (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The function `f : K → ℝ` is represented as a total function `f : ℝ → ℝ` constrained to `K`
  via `ContinuousOn f K`.
  Compactness of `K ⊆ ℝ` is represented by `IsCompact K` (equivalent to closed and bounded in `ℝ`
  by Heine–Borel).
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
Shows that a real sequence converging to `L` satisfies a uniform eventual upper bound `L + 1`.
-/
private lemma eventually_le_add_one_of_tendsto
    (a : ℕ → ℝ)
    (L : ℝ)
    (h_tendsto : Tendsto a atTop (𝓝 L)) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → a k ≤ L + 1 := by
  have h_metric := Metric.tendsto_atTop.mp h_tendsto 1 (by norm_num)
  obtain ⟨K₀, hK₀⟩ := h_metric
  refine ⟨K₀, fun k hk => ?_⟩
  have h_dist : |a k - L| < 1 := by
    simpa [Real.dist_eq] using hK₀ k hk
  linarith [(abs_lt.mp h_dist).2]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Weierstrass Global Boundedness Theorem: every real-valued function that is
continuous on a compact subset `K ⊆ ℝ` is bounded on `K` by some strictly positive constant `M`.
-/
theorem weierstrass_global_boundedness
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_cont : ContinuousOn f K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, |f x| ≤ M := by
  classical
  -- Milestone 1: Assume for contradiction that no positive global bound exists on `K`.
  by_contra h_unbounded
  push Not at h_unbounded
  -- Milestone 2: Construct a sequence `x : ℕ → ℝ` in `K` with `(n : ℝ) + 1 < |f (x n)|`.
  have h_exists : ∀ n : ℕ, ∃ x ∈ K, (n : ℝ) + 1 < |f x| := by
    intro n
    exact h_unbounded ((n : ℝ) + 1) (by positivity)
  choose x hx_mem hx_large using h_exists
  -- Milestone 3: By compactness (Bolzano–Weierstrass and closedness), extract a convergent
  -- subsequence `x ∘ φ` whose limit `x₀` lies in `K`.
  obtain ⟨x₀, hx₀_mem, φ, hφ_strictMono, hx_subseq⟩ := h_compact.tendsto_subseq hx_mem
  -- Milestone 4: Apply continuity on `K` at `x₀` to deduce convergence of `f ∘ x ∘ φ` to `f x₀`.
  have h_subseq_within : Tendsto (x ∘ φ) atTop (𝓝[K] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (x ∘ φ) hx_subseq
      (Eventually.of_forall fun k => hx_mem (φ k))
  have hf_subseq : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f x₀)) :=
    (h_cont.continuousWithinAt hx₀_mem).tendsto.comp h_subseq_within
  have hf_abs_subseq : Tendsto (fun k => |f (x (φ k))|) atTop (𝓝 |f x₀|) :=
    hf_subseq.abs
  -- Milestone 5: Bound the convergent sequence `|f (x (φ k))|` eventually by `C = |f x₀| + 1`.
  obtain ⟨K₀, hK₀⟩ :=
    eventually_le_add_one_of_tendsto (fun k => |f (x (φ k))|) |f x₀| hf_abs_subseq
  -- Milestone 6: Contradict the Archimedean property using `k = max K₀ N` and `k ≤ φ k`.
  obtain ⟨N, hN⟩ := exists_nat_gt (|f x₀| + 1)
  let k : ℕ := max K₀ N
  have hk_ge_K₀ : K₀ ≤ k := le_max_left K₀ N
  have hk_ge_N : N ≤ k := le_max_right K₀ N
  have hk_le_phi : k ≤ φ k := hφ_strictMono.id_le k
  have h_contradiction : |f x₀| + 1 < |f x₀| + 1 := by
    calc
      |f x₀| + 1 < (N : ℝ) := hN
      _ ≤ (k : ℝ) := by exact_mod_cast hk_ge_N
      _ ≤ (φ k : ℝ) := by exact_mod_cast hk_le_phi
      _ < (φ k : ℝ) + 1 := by linarith
      _ < |f (x (φ k))| := hx_large (φ k)
      _ ≤ |f x₀| + 1 := hK₀ k hk_ge_K₀
  exact lt_irrefl _ h_contradiction

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `weierstrass_global_boundedness` are jointly satisfiable by a
non-constant continuous function on a non-empty, nontrivial compact interval.
-/
lemma weierstrass_global_boundedness_witness :
    ∃ (K : Set ℝ) (f : ℝ → ℝ),
      IsCompact K ∧
      ContinuousOn f K ∧
      K.Nonempty ∧
      K.Nontrivial ∧
      (∃ x₁ ∈ K, ∃ x₂ ∈ K, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc (0 : ℝ) 1, id, isCompact_Icc, continuousOn_id, ?_, ?_, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.weierstrass_global_boundedness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_global_boundedness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.weierstrass_global_boundedness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_global_boundedness_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
