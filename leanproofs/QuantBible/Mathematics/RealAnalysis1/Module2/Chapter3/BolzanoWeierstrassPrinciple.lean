-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers
# Target: Lemma: The Bolzano-Weierstrass Principle
# Markdown Proof: [[Proof of the Bolzano-Weierstrass Principle]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Boundedness of `X ⊆ ℝ` is expressed atomically via `BddBelow X` and `BddAbove X`,
  and limit points are represented canonically via `AccPt p (𝓟 X)`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3

open Filter Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes the Bolzano-Weierstrass Principle: every bounded infinite subset `X`
of `ℝ` possesses at least one limit point in `ℝ`.
-/
theorem bolzano_weierstrass_principle
    (X : Set ℝ)
    (h_bdd_below : BddBelow X)
    (h_bdd_above : BddAbove X)
    (h_inf : X.Infinite) :
    ∃ p : ℝ, AccPt p (𝓟 X) := by
  classical
  -- Milestone 1: Enclose `X` within a closed bounded interval `[a, b]` with `a < b`.
  obtain ⟨a₀, ha₀⟩ := h_bdd_below
  obtain ⟨b₀, hb₀⟩ := h_bdd_above
  let a : ℝ := min a₀ b₀ - 1
  let b : ℝ := max a₀ b₀ + 1
  have h_ab : a < b := by
    have h_min_max : min a₀ b₀ ≤ max a₀ b₀ := min_le_max
    linarith
  have h_X_sub_I : X ⊆ Set.Icc a b := by
    intro x hx
    have hx_low : a₀ ≤ x := ha₀ hx
    have hx_high : x ≤ b₀ := hb₀ hx
    exact ⟨by linarith [min_le_left a₀ b₀], by linarith [le_max_right a₀ b₀]⟩
  -- Milestone 2: Suppose for contradiction that `X` has no limit point in `ℝ`.
  by_contra h_no_acc
  push Not at h_no_acc
  -- Milestone 3: Every `x ∈ [a, b]` admits an `ε`-neighborhood intersecting `X` finitely.
  have h_local_fin :
      ∀ x ∈ Set.Icc a b, ∃ ε > 0, (Set.Ioo (x - ε) (x + ε) ∩ X).Finite := by
    intro x _
    have h_not_acc : ¬ AccPt x (𝓟 X) := h_no_acc x
    rw [accPt_iff_nhds] at h_not_acc
    push Not at h_not_acc
    obtain ⟨V, hV_nhds, hV_sub⟩ := h_not_acc
    obtain ⟨ε, hε_pos, h_ball_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    refine ⟨ε, hε_pos, ?_⟩
    have h_Ioo_sub_V : Set.Ioo (x - ε) (x + ε) ⊆ V := by
      intro y hy
      apply h_ball_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h_inter_sub : Set.Ioo (x - ε) (x + ε) ∩ X ⊆ {x} := by
      intro y hy
      exact hV_sub y ⟨h_Ioo_sub_V hy.1, hy.2⟩
    exact (Set.finite_singleton x).subset h_inter_sub
  -- Construct the open cover `{U_ε(x)}_{x ∈ [a, b]}` of `[a, b]`.
  let ε : ℝ → ℝ := fun x =>
    if hx : x ∈ Set.Icc a b then (h_local_fin x hx).choose else 1
  let U : ℝ → Set ℝ := fun x => Set.Ioo (x - ε x) (x + ε x)
  have h_open : ∀ x ∈ Set.Icc a b, IsOpen (U x) := fun _ _ => isOpen_Ioo
  have h_cover : Set.Icc a b ⊆ ⋃ x ∈ Set.Icc a b, U x := by
    intro x hx
    have hε_pos : 0 < ε x := by
      dsimp only [ε]
      split_ifs
      exact (h_local_fin x hx).choose_spec.1
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    exact ⟨by linarith, by linarith⟩
  -- Milestone 4: Apply the Borel-Lebesgue Principle (`isCompact_Icc`) to extract a finite subcover.
  obtain ⟨F, hF_sub, hF_fin, hF_cover⟩ :=
    (isCompact_Icc (a := a) (b := b)).elim_finite_subcover_image h_open h_cover
  -- Milestone 5: Deduce that `X` is a finite union of finite sets, contradicting `h_inf`.
  have h_X_sub_union : X ⊆ ⋃ x ∈ F, (U x ∩ X) := by
    intro y hy
    have hy_I : y ∈ Set.Icc a b := h_X_sub_I hy
    obtain ⟨x, hxF, hyU⟩ := Set.mem_iUnion₂.mp (hF_cover hy_I)
    exact Set.mem_iUnion₂.mpr ⟨x, hxF, hyU, hy⟩
  have h_union_fin : (⋃ x ∈ F, (U x ∩ X)).Finite := by
    refine hF_fin.biUnion ?_
    intro x hxF
    have hx_I : x ∈ Set.Icc a b := hF_sub hxF
    dsimp only [U, ε]
    split_ifs
    exact (h_local_fin x hx_I).choose_spec.2
  have h_X_fin : X.Finite := h_union_fin.subset h_X_sub_union
  exact h_inf h_X_fin

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `bolzano_weierstrass_principle` are jointly satisfiable
by the bounded infinite interval `[0, 1]`.
-/
lemma bolzano_weierstrass_principle_witness :
    ∃ X : Set ℝ,
      BddBelow X ∧
      BddAbove X ∧
      X.Infinite ∧
      X.Nonempty := by
  refine ⟨Set.Icc (0 : ℝ) 1, bddBelow_Icc, bddAbove_Icc, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (1 : ℝ) / (n + 2)) ?_ ?_
    · intro m n hmn
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hmn' : (1 : ℝ) / ((m : ℝ) + 2) = (1 : ℝ) / ((n : ℝ) + 2) := hmn
      have h_eq : (n : ℝ) + 2 = (m : ℝ) + 2 := by
        calc
          (n : ℝ) + 2 = 1 / ((1 : ℝ) / ((n : ℝ) + 2)) := by field_simp
          _ = 1 / ((1 : ℝ) / ((m : ℝ) + 2)) := by rw [hmn']
          _ = (m : ℝ) + 2 := by field_simp
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
    · intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hn]
      linarith
  · exact ⟨0, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.bolzano_weierstrass_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_principle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.bolzano_weierstrass_principle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_principle_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3
