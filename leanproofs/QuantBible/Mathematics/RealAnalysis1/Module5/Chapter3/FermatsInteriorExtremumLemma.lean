-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.ClusterPt

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 3 - Mean Value Theorems and Monotonicity
# Target: Lemma: Fermat's Interior Extremum Lemma
# Markdown Proof: [[Proof of Fermat's Interior Extremum Lemma]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.8 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `E : Set ℝ` represents $E \subseteq \mathbb{R}$, `f : ℝ → ℝ` represents $f : E \to \mathbb{R}$,
  `x₀ : ℝ` with `h_mem : x₀ ∈ E` represents $x_0 \in E$,
  `h_acc_left : AccPt x₀ (𝓟 (E ∩ Set.Iio x₀))` and `h_acc_right : AccPt x₀ (𝓟 (E ∩ Set.Ioi x₀))`
  represent that $x_0$ is an accumulation point of $E^-$ and $E^+$,
  `h_ext : IsLocalMaxOn f E x₀ ∨ IsLocalMinOn f E x₀` represents that $x_0$ is an interior extremum
  of $f$ on $E$, and `hf : DifferentiableWithinAt ℝ f E x₀` represents differentiability of $f$
  at $x_0$ within $E$.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

open Filter Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Fermat's Interior Extremum Lemma: if `x₀ ∈ E` is an accumulation point of both
`E⁻ = {x ∈ E | x < x₀}` and `E⁺ = {x ∈ E | x > x₀}`, `x₀` is a local maximum or
local minimum of `f` on `E`, and `f` is differentiable at `x₀` within `E`, then
`derivWithin f E x₀ = 0`.
-/
theorem fermats_interior_extremum_lemma
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc_left : AccPt x₀ (𝓟 (E ∩ Set.Iio x₀)))
    (h_acc_right : AccPt x₀ (𝓟 (E ∩ Set.Ioi x₀)))
    (h_ext : IsLocalMaxOn f E x₀ ∨ IsLocalMinOn f E x₀)
    (hf : DifferentiableWithinAt ℝ f E x₀) :
    derivWithin f E x₀ = 0 := by
  -- Retain domain membership explicitly.
  have _ : x₀ ∈ E := h_mem
  -- One-sided punctured neighborhoods are nontrivial from bilateral accumulation.
  have h_ne_left : (𝓝[E ∩ Set.Iio x₀] x₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have h_cl : ClusterPt x₀ (𝓟 (E ∩ Set.Iio x₀)) := h_acc_left.clusterPt
    rw [mem_closure_iff_clusterPt]
    exact h_cl
  have h_ne_right : (𝓝[E ∩ Set.Ioi x₀] x₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have h_cl : ClusterPt x₀ (𝓟 (E ∩ Set.Ioi x₀)) := h_acc_right.clusterPt
    rw [mem_closure_iff_clusterPt]
    exact h_cl
  -- Case 1 helper: any function with a local maximum on `E` at `x₀` and derivative `L` has `L = 0`.
  have h_max_case : ∀ (g : ℝ → ℝ) (L : ℝ),
      IsLocalMaxOn g E x₀ → HasDerivWithinAt g L E x₀ → L = 0 := by
    intro g L h_max hg
    have h_slope : Tendsto (slope g x₀) (𝓝[E \ {x₀}] x₀) (𝓝 L) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hg
    -- Right-hand directional limit: slope ≤ 0 implies L ≤ 0.
    have h_sub_right : E ∩ Set.Ioi x₀ ⊆ E \ {x₀} := by
      intro x hx
      exact ⟨hx.1, ne_of_gt hx.2⟩
    have h_slope_right : Tendsto (slope g x₀) (𝓝[E ∩ Set.Ioi x₀] x₀) (𝓝 L) :=
      h_slope.mono_left (nhdsWithin_mono x₀ h_sub_right)
    have h_ev_right : ∀ᶠ x in 𝓝[E ∩ Set.Ioi x₀] x₀, slope g x₀ x ≤ 0 := by
      have h_max_right : ∀ᶠ x in 𝓝[E ∩ Set.Ioi x₀] x₀, g x ≤ g x₀ :=
        nhdsWithin_mono x₀ Set.inter_subset_left h_max
      have h_gt : ∀ᶠ x in 𝓝[E ∩ Set.Ioi x₀] x₀, x₀ < x :=
        eventually_nhdsWithin_of_forall fun x hx => hx.2
      filter_upwards [h_max_right, h_gt] with x hgx hlt
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgx) (le_of_lt (sub_pos.mpr hlt))
    have h_L_le : L ≤ 0 := le_of_tendsto h_slope_right h_ev_right
    -- Left-hand directional limit: slope ≥ 0 implies 0 ≤ L.
    have h_sub_left : E ∩ Set.Iio x₀ ⊆ E \ {x₀} := by
      intro x hx
      exact ⟨hx.1, ne_of_lt hx.2⟩
    have h_slope_left : Tendsto (slope g x₀) (𝓝[E ∩ Set.Iio x₀] x₀) (𝓝 L) :=
      h_slope.mono_left (nhdsWithin_mono x₀ h_sub_left)
    have h_ev_left : ∀ᶠ x in 𝓝[E ∩ Set.Iio x₀] x₀, 0 ≤ slope g x₀ x := by
      have h_max_left : ∀ᶠ x in 𝓝[E ∩ Set.Iio x₀] x₀, g x ≤ g x₀ :=
        nhdsWithin_mono x₀ Set.inter_subset_left h_max
      have h_lt : ∀ᶠ x in 𝓝[E ∩ Set.Iio x₀] x₀, x < x₀ :=
        eventually_nhdsWithin_of_forall fun x hx => hx.2
      filter_upwards [h_max_left, h_lt] with x hgx hlt
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hgx) (le_of_lt (sub_neg.mpr hlt))
    have h_L_ge : 0 ≤ L := ge_of_tendsto h_slope_left h_ev_left
    linarith
  -- Split into Case 1 (local maximum) and Case 2 (local minimum via `-f`).
  rcases h_ext with h_max | h_min
  · exact h_max_case f (derivWithin f E x₀) h_max hf.hasDerivWithinAt
  · have h_neg_max : IsLocalMaxOn (fun x => -f x) E x₀ := by
      filter_upwards [h_min] with x hx
      linarith
    have h_neg_zero : -derivWithin f E x₀ = 0 :=
      h_max_case (fun x => -f x) (-derivWithin f E x₀) h_neg_max hf.hasDerivWithinAt.neg
    linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `fermats_interior_extremum_lemma` are jointly
satisfiable by the non-constant parabola `f(x) = x^2` on `Set.univ` at `x₀ = 0`.
-/
lemma fermats_interior_extremum_lemma_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 (E ∩ Set.Iio x₀)) ∧
      AccPt x₀ (𝓟 (E ∩ Set.Ioi x₀)) ∧
      (IsLocalMaxOn f E x₀ ∨ IsLocalMinOn f E x₀) ∧
      DifferentiableWithinAt ℝ f E x₀ ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.univ, fun x => x ^ 2, 0, Set.mem_univ 0, ?_, ?_, Or.inr ?_, ?_,
    ⟨0, Set.mem_univ 0⟩, ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩⟩
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨-(ε / 2), hball ?_, ne_of_lt (by linarith),
      Set.mem_univ _, Set.mem_Iio.mpr (by linarith)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, hball ?_, ne_of_gt (half_pos hε), Set.mem_univ _, half_pos hε⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  · exact eventually_nhdsWithin_of_forall fun x _ => by
      dsimp only
      nlinarith
  · have h_deriv : HasDerivWithinAt (fun x : ℝ => x ^ 2) 0 Set.univ 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have h_eq : slope (fun x : ℝ => x ^ 2) 0 = id := by
        ext x
        rw [slope_def_field]
        by_cases hx : x = 0
        · simp [hx]
        · dsimp only [id]
          field_simp [hx]
          ring
      rw [h_eq]
      exact tendsto_id.mono_left nhdsWithin_le_nhds
    exact h_deriv.differentiableWithinAt

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.fermats_interior_extremum_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fermats_interior_extremum_lemma

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.fermats_interior_extremum_lemma_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fermats_interior_extremum_lemma_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
