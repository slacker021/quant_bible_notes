import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 1
# Target: Theorem: Positive Separation Between Disjoint Compact and Closed Sets
# Markdown Proof: [[Proof of the Positive Separation Between Disjoint Compact and Closed Sets]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1

open Metric Set Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (None required; canonical Mathlib types used)

-- Zone 4: Private Algebraic Helper Lemmas
/--
For a sequence of pairs with `dist (x k) (y k) < 1 / (k + 1)`, if a subsequence `x (φ j)`
converges to `x₀`, then the corresponding subsequence `y (φ j)` also converges to `x₀`.
-/
private lemma tendsto_of_dist_lt_inv_succ {m : ℕ}
    {x y : ℕ → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hdist : ∀ k, dist (x k) (y k) < 1 / ((k : ℝ) + 1))
    (hx : Tendsto (x ∘ φ) atTop (𝓝 x₀)) :
    Tendsto (y ∘ φ) atTop (𝓝 x₀) := by
  have h_inv_zero : Tendsto (fun j : ℕ => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have h_dx_zero : Tendsto (fun j : ℕ => dist (x (φ j)) x₀) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx
  have h_rhs_zero : Tendsto (fun j : ℕ => 1 / ((φ j : ℝ) + 1) + dist (x (φ j)) x₀) atTop (𝓝 0) := by
    simpa using h_inv_zero.add h_dx_zero
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun j => dist_nonneg) ?_ h_rhs_zero
  intro j
  have h_tri : dist (y (φ j)) x₀ ≤ dist (y (φ j)) (x (φ j)) + dist (x (φ j)) x₀ :=
    dist_triangle (y (φ j)) (x (φ j)) x₀
  have h_sym : dist (y (φ j)) (x (φ j)) = dist (x (φ j)) (y (φ j)) := dist_comm _ _
  have h_lt : dist (x (φ j)) (y (φ j)) < 1 / ((φ j : ℝ) + 1) := hdist (φ j)
  dsimp only [Function.comp_apply]
  linarith

-- Zone 5: Primary Target Theorem
/--
If `K ⊆ ℝᵐ` is non-empty and compact, `F ⊆ ℝᵐ` is non-empty and closed, and `K ∩ F = ∅`,
then the distance `inf { dist x y | x ∈ K, y ∈ F }` is strictly positive.
-/
theorem positive_separation_compact_closed
    {m : ℕ}
    (K F : Set (EuclideanSpace ℝ (Fin m)))
    (hK_ne : K.Nonempty)
    (hF_ne : F.Nonempty)
    (hK_compact : IsCompact K)
    (hF_closed : IsClosed F)
    (h_disj : Disjoint K F) :
    0 < sInf {r : ℝ | ∃ x ∈ K, ∃ y ∈ F, r = dist x y} := by
  set S : Set ℝ := {r : ℝ | ∃ x ∈ K, ∃ y ∈ F, r = dist x y}
  -- Milestone 1: Verify S is nonempty and bounded below by 0.
  obtain ⟨x₀, hx₀⟩ := hK_ne
  obtain ⟨y₀, hy₀⟩ := hF_ne
  have hS_ne : S.Nonempty := ⟨dist x₀ y₀, x₀, hx₀, y₀, hy₀, rfl⟩
  have hS_lb : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro r ⟨x, _, y, _, rfl⟩
    exact dist_nonneg
  have h_inf_nonneg : 0 ≤ sInf S := le_csInf hS_ne hS_lb
  -- Milestone 2: Suppose for contradiction that sInf S = 0.
  by_contra h_not_pos
  have h_inf_zero : sInf S = 0 := le_antisymm (le_of_not_gt h_not_pos) h_inf_nonneg
  -- Milestone 3: Extract sequences x_k ∈ K and y_k ∈ F with dist x_k y_k < 1 / (k + 1).
  have h_exists_pair : ∀ k : ℕ, ∃ x ∈ K, ∃ y ∈ F, dist x y < 1 / ((k : ℝ) + 1) := by
    intro k
    have h_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h_lt : sInf S < 1 / ((k : ℝ) + 1) := by linarith [h_inf_zero]
    obtain ⟨r, ⟨x, hx, y, hy, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne h_lt
    exact ⟨x, hx, y, hy, hr_lt⟩
  choose x hxK y hyF hdist using h_exists_pair
  -- Milestone 4: Apply compactness of K to obtain a convergent subsequence x (φ j) → x_*.
  obtain ⟨x_star, hx_star_K, φ, hφ_mono, hx_tendsto⟩ := hK_compact.tendsto_subseq hxK
  -- Milestone 5: Show y (φ j) → x_* by the triangle inequality and squeeze theorem.
  have hy_tendsto : Tendsto (y ∘ φ) atTop (𝓝 x_star) :=
    tendsto_of_dist_lt_inv_succ hφ_mono hdist hx_tendsto
  -- Milestone 6: Closedness of F implies x_* ∈ F, contradicting Disjoint K F.
  have hx_star_F : x_star ∈ F :=
    hF_closed.mem_of_tendsto hy_tendsto (Eventually.of_forall fun j => hyF (φ j))
  exact Set.disjoint_left.mp h_disj hx_star_K hx_star_F

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `positive_separation_compact_closed` are simultaneously
satisfiable in `ℝ¹` by non-empty disjoint singleton sets.
-/
lemma positive_separation_compact_closed_witness :
    ∃ (K F : Set (EuclideanSpace ℝ (Fin 1))),
      K.Nonempty ∧ F.Nonempty ∧ IsCompact K ∧ IsClosed F ∧ Disjoint K F := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have h_ne : x₀ ≠ x₁ := by
    intro h_eq
    have h_coord : (0 : ℝ) = (1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h_eq
    norm_num at h_coord
  refine ⟨{x₀}, {x₁}, Set.singleton_nonempty x₀, Set.singleton_nonempty x₁,
    isCompact_singleton, isClosed_singleton, Set.disjoint_singleton.mpr h_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.positive_separation_compact_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_separation_compact_closed

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.positive_separation_compact_closed_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_separation_compact_closed_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1
