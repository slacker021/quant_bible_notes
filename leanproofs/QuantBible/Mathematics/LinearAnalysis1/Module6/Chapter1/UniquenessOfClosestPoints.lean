-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.ParallelogramAndApollonius

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces (Chapter 1)
# Target: Uniqueness of Closest Points on Midpoint-Convex Sets and the Unit Sphere
# Markdown Proof:
  [[Proof of Uniqueness of Closest Points on Midpoint-Convex Sets and the Unit Sphere]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 6
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝔽 ∈ {ℝ, ℂ}` is formalized via Mathlib's `[RCLike 𝕜]`.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]` and
  `[InnerProductSpace 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1

-- Zone 5: Primary Target Theorems

section UniquenessOfClosestPoints

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/--
Part 1 (Uniqueness of Closest Points on Midpoint-Convex Sets):
If `E ⊆ V` is closed under midpoints and `u₁, u₂ ∈ E` both minimize `‖w - x‖` over `x ∈ E`,
then `u₁ = u₂`.
-/
theorem uniqueness_closest_point_midpoint_convex
    (E : Set V)
    (hE : ∀ u ∈ E, ∀ v ∈ E, ((1 / 2 : ℝ) : 𝕜) • (u + v) ∈ E)
    (w u₁ u₂ : V)
    (hu₁ : u₁ ∈ E) (hu₂ : u₂ ∈ E)
    (hmin₁ : ∀ x ∈ E, ‖w - u₁‖ ≤ ‖w - x‖)
    (hmin₂ : ∀ x ∈ E, ‖w - u₂‖ ≤ ‖w - x‖) :
    u₁ = u₂ := by
  have hd : ‖w - u₁‖ = ‖w - u₂‖ :=
    le_antisymm (hmin₁ u₂ hu₂) (hmin₂ u₁ hu₁)
  let m : V := ((1 / 2 : ℝ) : 𝕜) • (u₁ + u₂)
  have hm : m ∈ E := hE u₁ hu₁ u₂ hu₂
  have hle : ‖w - u₁‖ ≤ ‖w - m‖ := hmin₁ m hm
  have hle_sq : ‖w - u₁‖ ^ 2 ≤ ‖w - m‖ ^ 2 := by
    nlinarith [norm_nonneg (w - u₁), norm_nonneg (w - m)]
  have hmid := midpoint_identity (𝕜 := 𝕜) u₁ u₂ w
  have hsq_le : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by
    have h1 : ‖w - m‖ ^ 2 = ‖w - u₁‖ ^ 2 - ‖u₁ - u₂‖ ^ 2 / 4 := by
      have : ‖w - u₂‖ ^ 2 = ‖w - u₁‖ ^ 2 := by rw [hd]
      linarith
    linarith
  have hsq_eq : ‖u₁ - u₂‖ ^ 2 = 0 :=
    le_antisymm hsq_le (sq_nonneg _)
  have hnorm_eq : ‖u₁ - u₂‖ = 0 := by
    nlinarith [norm_nonneg (u₁ - u₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

/--
Part 2a (Closest Point on the Unit Sphere — Distance Formula):
For `v ≠ 0` in an inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`,
`‖v - (‖v‖⁻¹ : ℝ) • v‖ = |‖v‖ - 1|`.
-/
theorem dist_to_normalized_vector (v : V) (hv : v ≠ 0) :
    ‖v - ((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ = |‖v‖ - 1| := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
  have h_eq : v - ((‖v‖⁻¹ : ℝ) : 𝕜) • v = ((1 - ‖v‖⁻¹ : ℝ) : 𝕜) • v := by
    rw [show ((1 - ‖v‖⁻¹ : ℝ) : 𝕜) = (1 : 𝕜) - ((‖v‖⁻¹ : ℝ) : 𝕜) by push_cast; ring,
      sub_smul, one_smul]
  rw [h_eq, norm_smul, RCLike.norm_ofReal]
  have h_mul : |1 - ‖v‖⁻¹| * ‖v‖ = |(1 - ‖v‖⁻¹) * ‖v‖| := by
    rw [abs_mul, abs_of_pos hv_pos]
  rw [h_mul]
  congr 1
  field_simp [hv_ne]

/--
Part 2b (Closest Point on the Unit Sphere — Inequality and Equality Condition):
For `v ≠ 0` and any unit vector `u` (`‖u‖ = 1`),
1. `‖v - (‖v‖⁻¹) • v‖ ≤ ‖v - u‖`, and
2. equality holds iff `u = (‖v‖⁻¹) • v`.
-/
theorem closest_point_unit_sphere (v u : V) (hv : v ≠ 0) (hu : ‖u‖ = 1) :
    ‖v - ((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ ≤ ‖v - u‖ ∧
    (‖v - u‖ = ‖v - ((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ ↔ u = ((‖v‖⁻¹ : ℝ) : 𝕜) • v) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
  let v₀ : V := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have h_dist : ‖v - v₀‖ = |‖v‖ - 1| := dist_to_normalized_vector (𝕜 := 𝕜) v hv
  have h_le : ‖v - v₀‖ ≤ ‖v - u‖ := by
    rw [h_dist, ← hu]
    exact abs_norm_sub_norm_le v u
  have h_diff_sq :
      ‖v - u‖ ^ 2 - ‖v - v₀‖ ^ 2 = 2 * (‖v‖ - RCLike.re (inner 𝕜 v u)) := by
    have h1 : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * RCLike.re (inner 𝕜 v u) + 1 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hu]
      ring
    have h2 : ‖v - v₀‖ ^ 2 = ‖v‖ ^ 2 - 2 * ‖v‖ + 1 := by
      rw [h_dist, sq_abs]
      ring
    linarith
  have h_iff : ‖v - u‖ = ‖v - v₀‖ ↔ u = v₀ := by
    constructor
    · intro heq
      have h_sq_eq : ‖v - u‖ ^ 2 = ‖v - v₀‖ ^ 2 := by rw [heq]
      have h_re : RCLike.re (inner 𝕜 v u) = ‖v‖ := by linarith
      have h_u_v0_sq : ‖u - v₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq (𝕜 := 𝕜), hu]
        have hv0_norm : ‖v₀‖ = 1 := by
          simp only [v₀, norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hv_pos]
          field_simp [hv_ne]
        have h_inner_u_v0 : RCLike.re (inner 𝕜 u v₀) = 1 := by
          simp only [v₀, inner_smul_right, RCLike.mul_re,
            RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
          have hcomm : RCLike.re (inner 𝕜 u v) = RCLike.re (inner 𝕜 v u) := by
            rw [← inner_conj_symm u v, RCLike.conj_re]
          rw [hcomm, h_re]
          field_simp [hv_ne]
        rw [hv0_norm, h_inner_u_v0]
        ring
      have h_norm_zero : ‖u - v₀‖ = 0 := by
        nlinarith [norm_nonneg (u - v₀)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h_norm_zero)
    · intro h
      rw [h]
  exact ⟨h_le, h_iff⟩

-- Zone 6: Non-Vacuity Witness
/--
Explicit Non-Vacuity Witness on `ℝ²`:
`E = {(t, 0) : 0 ≤ t ≤ 1}`, `w = (2, 0)`, `v = (2, 0) ≠ 0`, `u = (1, 0)`.
-/
theorem non_vacuity_witness_closest_points :
    let E : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = !₂[t, 0]}
    let w : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    (∀ a ∈ E, ∀ b ∈ E, ((1 / 2 : ℝ) : ℝ) • (a + b) ∈ E) ∧
    u ∈ E ∧
    w ≠ 0 ∧
    ‖u‖ = 1 ∧
    u = (‖w‖⁻¹ : ℝ) • w := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨s, hs0, hs1, rfl⟩ b ⟨t, ht0, ht1, rfl⟩
    refine ⟨(s + t) / 2, by linarith, by linarith, ?_⟩
    ext i
    fin_cases i
    · simp; ring
    · simp
  · exact ⟨1, by norm_num, by norm_num, rfl⟩
  · intro h
    have h0 : (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun x => x 0) h
    norm_num at h0
  · rw [EuclideanSpace.norm_eq]
    simp
  · have hw_norm : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp
    rw [hw_norm]
    ext i
    fin_cases i <;> simp

end UniquenessOfClosestPoints

-- Zone 7: Axiom Audit

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.uniqueness_closest_point_midpoint_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_closest_point_midpoint_convex

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.closest_point_unit_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closest_point_unit_sphere

end QuantBible.LinearAnalysis1.Module6.Chapter1
