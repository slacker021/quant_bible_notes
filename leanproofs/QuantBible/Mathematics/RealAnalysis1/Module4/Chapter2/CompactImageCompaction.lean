-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.WeierstrassGlobalBoundedness
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.WeierstrassExtremeValueTheorem
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ImageOfIntervalContinuous
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Compact Image Compaction (and Compact Interval Image Corollary)
# Markdown Proof: [[Proof of Compact Image Compaction]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.14
  & Corollary (ISBN: 978-0070542358)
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
-- No additional helper lemmas are required; the proofs compose upstream Chapter 2 theorems directly.

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that the continuous image of a compact subset `K ⊆ ℝ` is compact in `ℝ`, deriving
boundedness from `weierstrass_global_boundedness` and closedness via sequential compactness of `K`.
-/
theorem compact_image_compaction
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_cont : ContinuousOn f K) :
    IsCompact (f '' K) := by
  -- Milestone 1: Boundedness of `f '' K` via `weierstrass_global_boundedness`.
  obtain ⟨M₀, _, hM₀_bound⟩ := weierstrass_global_boundedness K f h_compact h_cont
  have h_subset : f '' K ⊆ Set.Icc (-M₀) M₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact abs_le.mp (hM₀_bound x hx)
  -- Milestone 2: Closedness of `f '' K` via the sequential criterion.
  have h_seqClosed : IsSeqClosed (f '' K) := by
    intro y y₀ hy_mem hy_tendsto
    -- Extract preimages `x n ∈ K` with `f (x n) = y n`.
    choose x hx_mem hfx using hy_mem
    -- Extract a convergent subsequence `x ∘ φ → x₀ ∈ K` by compactness of `K`.
    obtain ⟨x₀, hx₀_mem, φ, hφ_strictMono, hx_subseq⟩ := h_compact.tendsto_subseq hx_mem
    -- Apply continuity on `K` at `x₀` to deduce `f (x (φ k)) → f x₀`.
    have h_subseq_within : Tendsto (x ∘ φ) atTop (𝓝[K] x₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (x ∘ φ) hx_subseq
        (Eventually.of_forall fun k => hx_mem (φ k))
    have hf_subseq : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f x₀)) :=
      (h_cont.continuousWithinAt hx₀_mem).tendsto.comp h_subseq_within
    -- On the other hand, `f (x (φ k)) = y (φ k) → y₀`.
    have hy_subseq : Tendsto (fun k => f (x (φ k))) atTop (𝓝 y₀) := by
      have h_eq : (fun k => f (x (φ k))) = fun k => y (φ k) := by
        funext k
        exact hfx (φ k)
      rw [h_eq]
      exact hy_tendsto.comp hφ_strictMono.tendsto_atTop
    -- By uniqueness of limits in `ℝ`, `f x₀ = y₀`, hence `y₀ ∈ f '' K`.
    have h_lim_eq : f x₀ = y₀ := tendsto_nhds_unique hf_subseq hy_subseq
    exact ⟨x₀, hx₀_mem, h_lim_eq⟩
  have h_closed : IsClosed (f '' K) := h_seqClosed.isClosed
  -- Milestone 3: Conclude compactness of `f '' K` as a closed subset of the compact interval `[-M₀, M₀]`.
  exact isCompact_Icc.of_isClosed_subset h_closed h_subset

/--
Special case for a closed bounded interval: if `a ≤ b` and `f : ℝ → ℝ` is continuous on `[a, b]`,
then `f '' [a, b]` is the closed interval `[sInf (f '' [a, b]), sSup (f '' [a, b])]`.
-/
theorem compact_interval_image_eq_Icc
    (a b : ℝ)
    (f : ℝ → ℝ)
    (hab : a ≤ b)
    (h_cont : ContinuousOn f (Set.Icc a b)) :
    f '' Set.Icc a b = Set.Icc (sInf (f '' Set.Icc a b)) (sSup (f '' Set.Icc a b)) := by
  have h_compact : IsCompact (Set.Icc a b) := isCompact_Icc
  have h_nonempty : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  -- Milestone 1: Obtain attained minimum and maximum via `weierstrass_extreme_value_theorem`.
  obtain ⟨x_min, hx_min_mem, x_max, hx_max_mem, h_min_le, h_le_max, h_eq_inf, h_eq_sup⟩ :=
    weierstrass_extreme_value_theorem (Set.Icc a b) f h_compact h_nonempty h_cont
  -- Milestone 2: `f '' [a, b]` is order-connected (an interval) via `image_of_interval_continuous`.
  have h_ord : Set.OrdConnected (f '' Set.Icc a b) :=
    image_of_interval_continuous (Set.Icc a b) Set.ordConnected_Icc f h_cont
  -- Milestone 3: Conclude equality of sets by double inclusion.
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h_eq_inf ▸ h_min_le x hx, h_eq_sup ▸ h_le_max x hx⟩
  · intro hy
    exact h_ord.out ⟨x_min, hx_min_mem, h_eq_inf⟩ ⟨x_max, hx_max_mem, h_eq_sup⟩ hy

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `compact_image_compaction` are jointly satisfiable by a
non-constant continuous function on a non-empty, nontrivial compact interval.
-/
lemma compact_image_compaction_witness :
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
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.compact_image_compaction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compact_image_compaction

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.compact_interval_image_eq_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compact_interval_image_eq_Icc

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.compact_image_compaction_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compact_image_compaction_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
