-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorGeneralRemainder

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Lagrange's Form of the Taylor Remainder
# Markdown Proof: [[Proof of Lagrange's Form of the Taylor Remainder]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Lagrange's Form of the Taylor Remainder)
# Signature Fidelity Note: Reuses `taylor_general_remainder` with `φ t = (x - t) ^ (n + 1)`
  for arbitrary distinct points `x₀ ≠ x`, yielding the intermediate point
  `ξ ∈ (min x₀ x, max x₀ x)` directly. Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open scoped BigOperators

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Supporting Definitions
-- (Reuses `iteratedDeriv` and `taylor_general_remainder` from `TaylorGeneralRemainder`.)

-- Zone 4: Helper Lemmas
private lemma hasDerivAt_sub_pow_succ (x t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => (x - s) ^ (n + 1)) (-((n + 1 : ℕ) : ℝ) * (x - t) ^ n) t := by
  have hsub : HasDerivAt (fun s => x - s) (-1) t := (hasDerivAt_id t).const_sub x
  have hpow := hsub.pow (n + 1)
  refine hpow.congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Lagrange's Form of the Taylor Remainder.**
Let `x₀ ≠ x` be distinct real numbers and let `J = [min x₀ x, max x₀ x]`.
If for every `k ≤ n`, `iteratedDeriv k f` is continuous on `J` and differentiable on
`(min x₀ x, max x₀ x)`, then there exists `ξ ∈ (min x₀ x, max x₀ x)` such that
`f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / k! * (x - x₀)^k =
  iteratedDeriv (n + 1) f ξ / (n + 1)! * (x - x₀)^(n + 1)`.
-/
theorem taylor_lagrange_remainder
    (n : ℕ)
    (f : ℝ → ℝ)
    (x₀ x : ℝ)
    (hne : x₀ ≠ x)
    (hf_cont : ∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x)))
    (hf_diff : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x))) :
    ∃ ξ ∈ Set.Ioo (min x₀ x) (max x₀ x),
      f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / (k.factorial : ℝ) * (x - x₀) ^ k =
        iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ) * (x - x₀) ^ (n + 1) := by
  let φ : ℝ → ℝ := fun t => (x - t) ^ (n + 1)
  have hφ_cont : ContinuousOn φ (Set.Icc (min x₀ x) (max x₀ x)) :=
    (continuousOn_const.sub continuousOn_id).pow (n + 1)
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo (min x₀ x) (max x₀ x)) := fun t _ =>
    (hasDerivAt_sub_pow_succ x t n).differentiableAt.differentiableWithinAt
  have hφ_ne : ∀ t ∈ Set.Ioo (min x₀ x) (max x₀ x), deriv φ t ≠ 0 := by
    intro t ht
    rw [(hasDerivAt_sub_pow_succ x t n).deriv]
    have hxt_ne : x - t ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2 : t < x := by simpa [max_eq_right (le_of_lt hlt)] using ht.2
        exact ne_of_gt (sub_pos.mpr h2)
      · have h1 : x < t := by simpa [min_eq_right (le_of_lt hgt)] using ht.1
        exact ne_of_lt (sub_neg.mpr h1)
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero (neg_ne_zero.mpr hn_ne) (pow_ne_zero n hxt_ne)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_general_remainder n f φ x₀ x hne hf_cont hf_diff hφ_cont hφ_diff hφ_ne
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [hξ_eq]
  have hφ_x : φ x = 0 := by simp [φ]
  have hφ_x0 : φ x₀ = (x - x₀) ^ (n + 1) := rfl
  have hφ_dξ : deriv φ ξ = -((n + 1 : ℕ) : ℝ) * (x - ξ) ^ n :=
    (hasDerivAt_sub_pow_succ x ξ n).deriv
  have hxξ_ne : x - ξ ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : ξ < x := by simpa [max_eq_right (le_of_lt hlt)] using hξ_mem.2
      exact ne_of_gt (sub_pos.mpr h2)
    · have h1 : x < ξ := by simpa [min_eq_right (le_of_lt hgt)] using hξ_mem.1
      exact ne_of_lt (sub_neg.mpr h1)
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow_ne : (x - ξ) ^ n ≠ 0 := pow_ne_zero n hxξ_ne
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hφ_x, hφ_x0, hφ_dξ, hfac]
  field_simp [hn_ne, hpow_ne, hnf_ne]
  ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `taylor_lagrange_remainder` are jointly satisfiable on `[0, 1]`
for `n = 1` with the non-constant quadratic function `f x = x ^ 2`.
-/
lemma taylor_lagrange_remainder_witness :
    ∃ (n : ℕ) (f : ℝ → ℝ) (x₀ x : ℝ),
      x₀ ≠ x ∧
      (∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x))) ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x))) := by
  refine ⟨1, fun x => x ^ 2, 0, 1, by norm_num, ?_, ?_⟩
  · intro k _
    exact (contDiff_id.pow 2).continuous_iteratedDeriv k le_top |>.continuousOn
  · intro k _
    have hcd : ContDiff ℝ ⊤ (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
    exact (hcd.differentiable_iteratedDeriv k (by simp)).differentiableOn

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.taylor_lagrange_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_lagrange_remainder

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.taylor_lagrange_remainder_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_lagrange_remainder_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
