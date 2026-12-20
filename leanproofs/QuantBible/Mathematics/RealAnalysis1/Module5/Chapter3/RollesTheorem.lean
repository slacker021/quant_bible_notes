-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Rolle's Theorem
# Markdown Proof: [[Proof of Rolle's Theorem]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Rolle's Theorem)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Rolle's Theorem.** Let `f : ℝ → ℝ` be defined on a non-degenerate closed interval `[a, b]`
with `a < b`. If `f` is continuous on `[a, b]`, differentiable on the open interval `(a, b)`,
and satisfies `f a = f b`, then there exists `ξ ∈ (a, b)` such that `deriv f ξ = 0`.
-/
theorem rolles_theorem
    (f : ℝ → ℝ)
    (a b : ℝ)
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (heq : f a = f b) :
    ∃ ξ ∈ Set.Ioo a b, deriv f ξ = 0 := by
  -- Apply the Second Weierstrass Theorem on the compact non-empty interval [a, b].
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨xM, hxM_mem, hxM_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hmin_le_max : f xm ≤ f xM := hxm_min hxM_mem
  -- Split into the two mutually exhaustive cases: f xm = f xM (constant) or f xm < f xM.
  rcases hmin_le_max.eq_or_lt with h_const | h_strict
  · -- Case 1: f is identically constant on [a, b]; pick the midpoint ξ = (a + b) / 2.
    let ξ : ℝ := (a + b) / 2
    have hξ_mem : ξ ∈ Set.Ioo a b := ⟨by dsimp [ξ]; linarith, by dsimp [ξ]; linarith⟩
    refine ⟨ξ, hξ_mem, ?_⟩
    have h_ev : f =ᶠ[nhds ξ] fun _ => f xM := by
      filter_upwards [isOpen_Ioo.mem_nhds hξ_mem] with x hx
      have hx_icc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
      exact le_antisymm (hxM_max hx_icc) (h_const ▸ hxm_min hx_icc)
    rw [h_ev.deriv_eq, deriv_const]
  · -- Case 2: At least one of the global extrema lies strictly inside (a, b).
    by_cases hM_gt : f a < f xM
    · have hxM_ne_a : xM ≠ a := by
        intro h; rw [h] at hM_gt; exact lt_irrefl _ hM_gt
      have hxM_ne_b : xM ≠ b := by
        intro h; rw [h, ← heq] at hM_gt; exact lt_irrefl _ hM_gt
      have hxM_ioo : xM ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hxM_mem.1 hxM_ne_a.symm, lt_of_le_of_ne hxM_mem.2 hxM_ne_b⟩
      refine ⟨xM, hxM_ioo, ?_⟩
      have _ : DifferentiableAt ℝ f xM :=
        (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hxM_ioo))
      have h_local : IsLocalMax f xM :=
        hxM_max.isLocalMax (Icc_mem_nhds hxM_ioo.1 hxM_ioo.2)
      exact h_local.deriv_eq_zero
    · have hm_lt : f xm < f a := by
        have hM_le : f xM ≤ f a := le_of_not_gt hM_gt
        exact lt_of_lt_of_le h_strict hM_le
      have hxm_ne_a : xm ≠ a := by
        intro h; rw [h] at hm_lt; exact lt_irrefl _ hm_lt
      have hxm_ne_b : xm ≠ b := by
        intro h; rw [h, ← heq] at hm_lt; exact lt_irrefl _ hm_lt
      have hxm_ioo : xm ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hxm_mem.1 hxm_ne_a.symm, lt_of_le_of_ne hxm_mem.2 hxm_ne_b⟩
      refine ⟨xm, hxm_ioo, ?_⟩
      have h_local : IsLocalMin f xm :=
        hxm_min.isLocalMin (Icc_mem_nhds hxm_ioo.1 hxm_ioo.2)
      exact h_local.deriv_eq_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `rolles_theorem` are jointly satisfiable on `[-1, 1]`
with the non-constant quadratic function `f x = x * x`.
-/
lemma rolles_theorem_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧
      f a = f b ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨fun x => x * x, -1, 1, by norm_num, ?_, ?_, by norm_num,
    ⟨0, by constructor <;> norm_num, 1, by constructor <;> norm_num, by norm_num⟩⟩
  · exact (continuous_id.mul continuous_id).continuousOn
  · exact (differentiable_id.mul differentiable_id).differentiableOn

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.rolles_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rolles_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.rolles_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rolles_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
