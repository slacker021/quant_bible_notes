-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Monotonicity, Local Extrema, and Curve Analysis
# Target: Strict Monotonicity Under Isolated Stationary Zeros
# Markdown Proof: [[Proof of Strict Monotonicity Under Isolated Stationary Zeros]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `a b : ℝ` with `hab : a < b` defines the open interval `(a, b)`,
  `f : ℝ → ℝ` with `hf : DifferentiableOn ℝ f (Set.Ioo a b)` represents a differentiable function,
  `hderiv : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv f x` represents `f'(x) ≥ 0` on `(a, b)`,
  `hno_open` asserts that the stationary zero set `Z := {x ∈ (a, b) | f'(x) = 0}` contains no
  non-empty open subinterval `(α, β)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

open Filter Topology

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Strict Monotonicity Under Isolated Stationary Zeros:
Let `a < b`, and let `f : ℝ → ℝ` be differentiable on `(a, b)` with `f'(x) ≥ 0` for all
`x ∈ (a, b)`. If the stationary zero set `Z := {x ∈ (a, b) | f'(x) = 0}` contains no
non-empty open subinterval `(α, β)`, then `f` is strictly increasing on `(a, b)`.
-/
theorem strict_monotonicity_isolated_zeros
    (a b : ℝ)
    (f : ℝ → ℝ)
    (hab : a < b)
    (hf : DifferentiableOn ℝ f (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv f x)
    (hno_open : ¬ ∃ α β : ℝ, α < β ∧ Set.Ioo α β ⊆ {x ∈ Set.Ioo a b | deriv f x = 0}) :
    StrictMonoOn f (Set.Ioo a b) := by
  have _ : a < b := hab
  -- Step 1: f is non-decreasing on (a, b) by the mean value theorem.
  have hmono : MonotoneOn f (Set.Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b) hf.continuousOn ?_ ?_
    · rw [interior_Ioo]
      exact hf
    · rw [interior_Ioo]
      exact hderiv
  -- Step 2: Prove strict monotonicity by contradiction.
  intro x₁ hx₁ x₂ hx₂ hlt
  have hle : f x₁ ≤ f x₂ := hmono hx₁ hx₂ hlt.le
  by_contra hnot
  have heq : f x₁ = f x₂ := le_antisymm hle (le_of_not_gt hnot)
  -- Step 3: f is constant on [x₁, x₂].
  have hconst : ∀ x ∈ Set.Icc x₁ x₂, f x = f x₁ := by
    intro x hx
    have hx_in : x ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hx₁.1 hx.1, lt_of_le_of_lt hx.2 hx₂.2⟩
    have h1 : f x₁ ≤ f x := hmono hx₁ hx_in hx.1
    have h2 : f x ≤ f x₂ := hmono hx_in hx₂ hx.2
    linarith
  -- Step 4-5: f'(x) = 0 on the non-empty open subinterval (x₁, x₂) ⊆ Z.
  apply hno_open
  refine ⟨x₁, x₂, hlt, ?_⟩
  intro x hx
  refine ⟨⟨lt_trans hx₁.1 hx.1, lt_trans hx.2 hx₂.2⟩, ?_⟩
  have hmem : Set.Ioo x₁ x₂ ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hev : f =ᶠ[𝓝 x] fun _ => f x₁ :=
    Filter.eventually_of_mem hmem (fun y hy => hconst y (Set.Ioo_subset_Icc_self hy))
  rw [hev.deriv_eq, deriv_const]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `strict_monotonicity_isolated_zeros` are jointly satisfiable
by `f(x) = x^3` on `(-1, 1)`, which has a genuine stationary zero at `x = 0` yet contains
no non-empty open interval in its stationary zero set.
-/
lemma strict_monotonicity_isolated_zeros_witness :
    ∃ (a b : ℝ) (f : ℝ → ℝ),
      a < b ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, 0 ≤ deriv f x) ∧
      (¬ ∃ α β : ℝ, α < β ∧ Set.Ioo α β ⊆ {x ∈ Set.Ioo a b | deriv f x = 0}) ∧
      (∃ x ∈ Set.Ioo a b, deriv f x = 0) := by
  refine ⟨-1, 1, fun x => x ^ 3, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact (differentiable_pow 3).differentiableOn
  · intro x _
    have hd : deriv (fun y : ℝ => y ^ 3) x = 3 * x ^ 2 := by
      simp
    rw [hd]
    nlinarith [sq_nonneg x]
  · rintro ⟨α, β, hαβ, hsub⟩
    have hmid : (α + β) / 2 ∈ Set.Ioo α β := ⟨by linarith, by linarith⟩
    have hq : (α + 3 * β) / 4 ∈ Set.Ioo α β := ⟨by linarith, by linarith⟩
    have h1 := (hsub hmid).2
    have h2 := (hsub hq).2
    have hd1 : deriv (fun y : ℝ => y ^ 3) ((α + β) / 2) = 3 * ((α + β) / 2) ^ 2 := by
      simp
    have hd2 : deriv (fun y : ℝ => y ^ 3) ((α + 3 * β) / 4) = 3 * ((α + 3 * β) / 4) ^ 2 := by
      simp
    rw [hd1] at h1
    rw [hd2] at h2
    have hm0 : (α + β) / 2 = 0 := by nlinarith
    have hq0 : (α + 3 * β) / 4 = 0 := by nlinarith
    linarith
  · refine ⟨0, by norm_num, ?_⟩
    simp

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.strict_monotonicity_isolated_zeros' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_monotonicity_isolated_zeros

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.strict_monotonicity_isolated_zeros_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_monotonicity_isolated_zeros_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
