-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces (Chapter 1)
# Target: The Parallelogram Equality and Apollonius's Identity
# Markdown Proof: [[Proof of the Parallelogram Equality and Apollonius Identity]]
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

section ParallelogramAndMidpoint

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

include 𝕜 in
/--
Part 1 (The Parallelogram Equality):
For any inner product space `V` over `𝕜 ∈ {ℝ, ℂ}` and any `u, v ∈ V`,
`‖u + v‖^2 + ‖u - v‖^2 = 2 * (‖u‖^2 + ‖v‖^2)`.
-/
theorem parallelogram_equality (u v : V) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h := parallelogram_law_with_norm 𝕜 u v
  nlinarith [sq_nonneg ‖u + v‖, sq_nonneg ‖u - v‖, sq_nonneg ‖u‖, sq_nonneg ‖v‖]

/--
Part 2 (The Midpoint Identity):
For any inner product space `V` over `𝕜 ∈ {ℝ, ℂ}` and any `u, v, w ∈ V`,
`‖w - (1/2) • (u + v)‖^2 = (‖w - u‖^2 + ‖w - v‖^2) / 2 - ‖u - v‖^2 / 4`.
-/
theorem midpoint_identity (u v w : V) :
    ‖w - ((1 / 2 : ℝ) : 𝕜) • (u + v)‖ ^ 2 =
      (‖w - u‖ ^ 2 + ‖w - v‖ ^ 2) / 2 - ‖u - v‖ ^ 2 / 4 := by
  let x : V := w - u
  let y : V := w - v
  have h_add : x + y = ((2 : ℝ) : 𝕜) • (w - ((1 / 2 : ℝ) : 𝕜) • (u + v)) := by
    simp only [x, y, smul_sub, smul_smul, smul_add]
    have h2 : ((2 : ℝ) : 𝕜) * ((1 / 2 : ℝ) : 𝕜) = 1 := by
      push_cast
      norm_num
    rw [h2, one_smul]
    have h2w : ((2 : ℝ) : 𝕜) • w = w + w := by
      rw [show ((2 : ℝ) : 𝕜) = (1 : 𝕜) + (1 : 𝕜) by push_cast; norm_num, add_smul, one_smul]
    rw [h2w]
    simp only [one_smul]
    abel
  have h_sub : x - y = v - u := by
    simp only [x, y]
    abel
  have h_para := parallelogram_equality (𝕜 := 𝕜) x y
  rw [h_add, h_sub] at h_para
  have h_scale_2 :
      ‖((2 : ℝ) : 𝕜) • (w - ((1 / 2 : ℝ) : 𝕜) • (u + v))‖ ^ 2 =
        4 * ‖w - ((1 / 2 : ℝ) : 𝕜) • (u + v)‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    have h_n2 : ‖((2 : ℝ) : 𝕜)‖ = 2 := by
      rw [RCLike.norm_ofReal]
      norm_num
    rw [h_n2]
    norm_num
  have h_norm_sub : ‖v - u‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [norm_sub_rev]
  rw [h_scale_2, h_norm_sub] at h_para
  linarith

end ParallelogramAndMidpoint

section Apollonius

/--
Part 3 (Apollonius's Identity):
Given triangle side lengths `a, b, c ≥ 0` satisfying the triangle inequalities,
there exists a realization `u, v, w ∈ ℝ²` with `‖w - u‖ = a`, `‖w - v‖ = b`, `‖u - v‖ = c`,
and for `d = ‖w - (1/2) • (u + v)‖`, we have `a^2 + b^2 = (1/2) * c^2 + 2 * d^2`.
-/
theorem apollonius_identity
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : c ≤ a + b) (hac : b ≤ a + c) (hbc : a ≤ b + c) :
    ∃ (u v w : EuclideanSpace ℝ (Fin 2)),
      ‖w - u‖ = a ∧
      ‖w - v‖ = b ∧
      ‖u - v‖ = c ∧
      a ^ 2 + b ^ 2 = (1 / 2 : ℝ) * c ^ 2 + 2 * ‖w - (1 / 2 : ℝ) • (u + v)‖ ^ 2 := by
  by_cases hc0 : c = 0
  · subst hc0
    have hab_eq : a = b := by linarith
    let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[a, 0]
    have h_wu : ‖w - u‖ = a := by
      rw [EuclideanSpace.norm_eq]
      simp [w, u, Real.sqrt_sq ha]
    have h_wv : ‖w - v‖ = b := by
      rw [← hab_eq, EuclideanSpace.norm_eq]
      simp [w, v, Real.sqrt_sq ha]
    have h_uv : ‖u - v‖ = 0 := by
      simp [u, v]
    have h_mid := midpoint_identity (𝕜 := ℝ) u v w
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h_mid
    have h_wu_sq : ‖w - u‖ ^ 2 = a ^ 2 := by rw [h_wu]
    have h_wv_sq : ‖w - v‖ ^ 2 = b ^ 2 := by rw [h_wv]
    have h_uv_sq : ‖u - v‖ ^ 2 = 0 := by rw [h_uv]; ring
    exact ⟨u, v, w, h_wu, h_wv, h_uv, by linarith⟩
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    let x0 : ℝ := (a ^ 2 + c ^ 2 - b ^ 2) / (2 * c)
    have h_disc_nonneg : 0 ≤ a ^ 2 - x0 ^ 2 := by
      have h_eq :
          a ^ 2 - x0 ^ 2 =
            ((b + a - c) * (b - a + c) * (a + c + b) * (a + c - b)) / (4 * c ^ 2) := by
        dsimp [x0]
        field_simp [hc_pos.ne']
        ring
      rw [h_eq]
      apply div_nonneg
      · have h1 : 0 ≤ b + a - c := by linarith
        have h2 : 0 ≤ b - a + c := by linarith
        have h3 : 0 ≤ a + c + b := by linarith
        have h4 : 0 ≤ a + c - b := by linarith
        positivity
      · positivity
    let y0 : ℝ := Real.sqrt (a ^ 2 - x0 ^ 2)
    let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[c, 0]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[x0, y0]
    have hy0_sq : y0 ^ 2 = a ^ 2 - x0 ^ 2 := Real.sq_sqrt h_disc_nonneg
    have h_wu : ‖w - u‖ = a := by
      rw [EuclideanSpace.norm_eq]
      simp [w, u, Fin.sum_univ_two, hy0_sq, Real.sqrt_sq ha]
    have h_wv : ‖w - v‖ = b := by
      rw [EuclideanSpace.norm_eq]
      have h_sum : (x0 - c) ^ 2 + y0 ^ 2 = b ^ 2 := by
        rw [hy0_sq]
        dsimp [x0]
        field_simp [hc_pos.ne']
        ring
      simp [w, v, Fin.sum_univ_two, h_sum, Real.sqrt_sq hb]
    have h_uv : ‖u - v‖ = c := by
      rw [EuclideanSpace.norm_eq]
      simp [u, v, Fin.sum_univ_two, Real.sqrt_sq hc]
    have h_mid := midpoint_identity (𝕜 := ℝ) u v w
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h_mid
    rw [h_wu, h_wv, h_uv] at h_mid
    exact ⟨u, v, w, h_wu, h_wv, h_uv, by linarith⟩

/--
Certifies non-vacuity and non-degeneracy of the parallelogram equality and midpoint identity
using the explicit witness `u = (1, 0)`, `v = (0, 1)`, `w = (1, 1)` in `ℝ²`.
-/
lemma parallelogram_and_midpoint_witness :
    ∃ (u v w : EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ∧
      ‖w - (1 / 2 : ℝ) • (u + v)‖ ^ 2 = (‖w - u‖ ^ 2 + ‖w - v‖ ^ 2) / 2 - ‖u - v‖ ^ 2 / 4 := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let w : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  refine ⟨u, v, w, ?_, ?_, ?_, parallelogram_equality (𝕜 := ℝ) u v,
    midpoint_identity (𝕜 := ℝ) u v w⟩
  · intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [u] at this
  · intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [v] at this
  · intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [w] at this

end Apollonius

-- Axiom Audit
/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.parallelogram_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parallelogram_equality

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.midpoint_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms midpoint_identity

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.apollonius_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms apollonius_identity

end QuantBible.LinearAnalysis1.Module6.Chapter1
