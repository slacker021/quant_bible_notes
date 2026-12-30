import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Volume: Linear Analysis 1 — Module 7: Operators on Inner Product Spaces
# Chapter: Chapter 6 — Consequences of Singular Value Decomposition
# Target: Norm Axioms, Reverse Triangle Inequality, and Metric Structure of the Operator Norm
# Markdown Proof: [[Proof of Norm Axioms and Metric Structure of the Operator Norm]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7E
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every theorem uses Mathlib's canonical operator norm `‖·‖` on
  `V →L[𝕜] W` over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), with `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, and the same for `W`.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[NormedAddCommGroup W]`, `[InnerProductSpace 𝕜 V]`, `[InnerProductSpace 𝕜 W]`,
  `[FiniteDimensional 𝕜 V]`, `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Part1NormAxioms

/--
Establishes nonnegativity of the operator norm: `0 ≤ ‖T‖` for every continuous linear map
`T : V →L[𝕜] W`.
-/
theorem operator_norm_nonneg (T : V →L[𝕜] W) : 0 ≤ ‖T‖ := by
  exact norm_nonneg T

/--
Establishes definiteness of the operator norm: `‖T‖ = 0 ↔ T = 0`.
-/
theorem operator_norm_eq_zero_iff (T : V →L[𝕜] W) : ‖T‖ = 0 ↔ T = 0 := by
  constructor
  · intro h_zero
    ext v
    have h_bound : ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    have h_le : ‖T v‖ ≤ 0 := by
      calc
        ‖T v‖ ≤ ‖T‖ * ‖v‖ := h_bound
        _ = 0 * ‖v‖ := by rw [h_zero]
        _ = 0 := by ring
    have h_tv_zero : ‖T v‖ = 0 := le_antisymm h_le (norm_nonneg (T v))
    exact norm_eq_zero.mp h_tv_zero
  · intro h_T
    rw [h_T]
    exact norm_zero

/--
Establishes absolute homogeneity of the operator norm: `‖a • T‖ = ‖a‖ * ‖T‖`.
-/
theorem operator_norm_smul (a : 𝕜) (T : V →L[𝕜] W) : ‖a • T‖ = ‖a‖ * ‖T‖ := by
  exact norm_smul a T

/--
Establishes the triangle inequality for the operator norm: `‖S + T‖ ≤ ‖S‖ + ‖T‖`.
-/
theorem operator_norm_add_le (S T : V →L[𝕜] W) : ‖S + T‖ ≤ ‖S‖ + ‖T‖ := by
  exact norm_add_le S T

end Part1NormAxioms

section Part2ReverseTriangleInequality

/--
Establishes the reverse triangle inequality for the operator norm:
`|‖S‖ - ‖T‖| ≤ ‖S - T‖`.
-/
theorem operator_norm_reverse_triangle (S T : V →L[𝕜] W) :
    |‖S‖ - ‖T‖| ≤ ‖S - T‖ := by
  have h1 : ‖S‖ - ‖T‖ ≤ ‖S - T‖ := by
    have h_tri : ‖(S - T) + T‖ ≤ ‖S - T‖ + ‖T‖ := operator_norm_add_le (S - T) T
    have h_eq : (S - T) + T = S := sub_add_cancel S T
    rw [h_eq] at h_tri
    linarith
  have h2 : ‖T‖ - ‖S‖ ≤ ‖S - T‖ := by
    have h_tri : ‖(T - S) + S‖ ≤ ‖T - S‖ + ‖S‖ := operator_norm_add_le (T - S) S
    have h_eq : (T - S) + S = T := sub_add_cancel T S
    rw [h_eq] at h_tri
    have h_sym : ‖T - S‖ = ‖S - T‖ := by
      calc
        ‖T - S‖ = ‖(-1 : 𝕜) • (S - T)‖ := by simp [neg_sub]
        _ = ‖(-1 : 𝕜)‖ * ‖S - T‖ := operator_norm_smul (-1 : 𝕜) (S - T)
        _ = 1 * ‖S - T‖ := by simp
        _ = ‖S - T‖ := one_mul _
    rw [h_sym] at h_tri
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

end Part2ReverseTriangleInequality

section Part3MetricStructure

/--
Verifies all four metric axioms for the operator-norm distance `d(S, T) := ‖S - T‖`
on `V →L[𝕜] W`: nonnegativity, identity of indiscernibles, symmetry, and the triangle
inequality.
-/
theorem operator_norm_metric_axioms (R S T : V →L[𝕜] W) :
    0 ≤ ‖S - T‖ ∧
    (‖S - T‖ = 0 ↔ S = T) ∧
    ‖S - T‖ = ‖T - S‖ ∧
    ‖R - T‖ ≤ ‖R - S‖ + ‖S - T‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact operator_norm_nonneg (S - T)
  · rw [operator_norm_eq_zero_iff (S - T), sub_eq_zero]
  · calc
      ‖S - T‖ = ‖(-1 : 𝕜) • (T - S)‖ := by simp [neg_sub]
      _ = ‖(-1 : 𝕜)‖ * ‖T - S‖ := operator_norm_smul (-1 : 𝕜) (T - S)
      _ = 1 * ‖T - S‖ := by simp
      _ = ‖T - S‖ := one_mul _
  · calc
      ‖R - T‖ = ‖(R - S) + (S - T)‖ := by
        congr 1
        abel
      _ ≤ ‖R - S‖ + ‖S - T‖ := operator_norm_add_le (R - S) (S - T)

end Part3MetricStructure

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the operator norm axioms and metric structure hold on a concrete
non-degenerate model over `ℝ` with distinct nonzero continuous linear maps.
-/
lemma operator_norm_axioms_witness :
    ∃ (S T : ℝ →L[ℝ] ℝ),
      S ≠ 0 ∧
      T ≠ 0 ∧
      S ≠ T ∧
      0 ≤ ‖S‖ ∧
      ‖S + T‖ ≤ ‖S‖ + ‖T‖ ∧
      |‖S‖ - ‖T‖| ≤ ‖S - T‖ ∧
      ‖S - T‖ = ‖T - S‖ := by
  let S : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let T : ℝ →L[ℝ] ℝ := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨S, T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h_zero
    have h_val : S 1 = 0 := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h_zero
    norm_num [S] at h_val
  · intro h_zero
    have h_val : T 1 = 0 := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h_zero
    norm_num [T] at h_val
  · intro h_eq
    have h_val : S 1 = T 1 := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h_eq
    norm_num [S, T] at h_val
  · exact operator_norm_nonneg S
  · exact operator_norm_add_le S T
  · exact operator_norm_reverse_triangle S T
  · exact (operator_norm_metric_axioms S S T).2.2.1

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.operator_norm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_norm_nonneg

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.operator_norm_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_norm_eq_zero_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.operator_norm_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_norm_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.operator_norm_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_norm_add_le

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.operator_norm_reverse_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_norm_reverse_triangle

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.operator_norm_metric_axioms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_norm_metric_axioms

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.operator_norm_axioms_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_norm_axioms_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
