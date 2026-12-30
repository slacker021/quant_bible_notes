/-
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 6 - Consequences of Singular Value Decomposition
# Target: Image of Parallelepipeds and SVD-Aligned Boxes under Invertible Operators
# Markdown Proof:
  [[Proof of Image of Parallelepipeds and SVD-Aligned Boxes under Invertible Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open scoped BigOperators InnerProductSpace

section ImageOfParallelepipeds

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the open parallelepiped spanned by a finite tuple of vectors in `V`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
(DOI: `10.1007/978-3-031-41026-0`).
-/
def openParallelepiped {n : ℕ} (v : Fin n → V) : Set V :=
  {w : V | ∃ a : Fin n → ℝ, (∀ k, 0 < a k ∧ a k < 1) ∧ w = ∑ k, (a k : 𝕜) • v k}

/--
Defines the translate of an open parallelepiped by a vector `u ∈ V`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
(DOI: `10.1007/978-3-031-41026-0`).
-/
def translatedParallelepiped {n : ℕ} (u : V) (v : Fin n → V) : Set V :=
  (fun w => u + w) '' openParallelepiped (𝕜 := 𝕜) v

/--
Verifies that the empty open parallelepiped collapses to the singleton `{0}`.
-/
lemma openParallelepiped_zero (v : Fin 0 → V) :
    openParallelepiped (𝕜 := 𝕜) v = {0} := by
  ext w
  constructor
  · rintro ⟨a, _, hw⟩
    simpa using hw
  · intro hw
    refine ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, ?_⟩
    simpa using hw

-- Zone 4: Private Algebraic Helper Lemmas
/--
Distributes a linear map across a translation and a finite real-scalar linear combination.
-/
private lemma linear_map_add_sum {n : ℕ}
    (T : V →ₗ[𝕜] V) (u : V) (v : Fin n → V) (a : Fin n → ℝ) :
    T (u + ∑ k, (a k : 𝕜) • v k) = T u + ∑ k, (a k : 𝕜) • T (v k) := by
  rw [map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_smul]

-- Zone 5: Primary Target Theorems
/--
Establishes the boundary case `n = 0` for the image of a translated parallelepiped
under a linear operator.
-/
theorem image_of_parallelepiped_boundary_zero
    (T : V →ₗ[𝕜] V)
    (v : Fin 0 → V) :
    T '' translatedParallelepiped (𝕜 := 𝕜) 0 v =
      translatedParallelepiped (𝕜 := 𝕜) (T 0) v := by
  have h_open : openParallelepiped (𝕜 := 𝕜) v = {0} :=
    openParallelepiped_zero (𝕜 := 𝕜) v
  rw [translatedParallelepiped, translatedParallelepiped, h_open]
  simp

/--
Shows that an invertible linear operator maps a translated open parallelepiped to the
translated open parallelepiped spanned by the images of the generating vectors, preserving
linear independence.
-/
theorem image_of_parallelepiped {n : ℕ}
    (T : V ≃ₗ[𝕜] V)
    (u : V)
    (v : Fin n → V)
    (h_indep : LinearIndependent 𝕜 v) :
    LinearIndependent 𝕜 (fun k => T (v k)) ∧
      T '' translatedParallelepiped (𝕜 := 𝕜) u v =
        translatedParallelepiped (𝕜 := 𝕜) (T u) (fun k => T (v k)) := by
  constructor
  · exact h_indep.map' T.toLinearMap T.ker
  · ext y
    constructor
    · rintro ⟨x, ⟨w, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      have h_lin :
          T (u + ∑ k, (a k : 𝕜) • v k) = T u + ∑ k, (a k : 𝕜) • T (v k) :=
        linear_map_add_sum (𝕜 := 𝕜) T.toLinearMap u v a
      refine ⟨∑ k, (a k : 𝕜) • T (v k), ⟨a, ha, rfl⟩, ?_⟩
      exact h_lin.symm
    · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
      have h_lin :
          T (u + ∑ k, (a k : 𝕜) • v k) = T u + ∑ k, (a k : 𝕜) • T (v k) :=
        linear_map_add_sum (𝕜 := 𝕜) T.toLinearMap u v a
      refine ⟨u + ∑ k, (a k : 𝕜) • v k, ⟨∑ k, (a k : 𝕜) • v k, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
      exact h_lin

/--
Shows that under an invertible operator with singular value decomposition
`T w = ∑ k, s_k ⟨w, e_k⟩ f_k` and strictly positive singular values `s_k > 0`, the image
of an SVD-aligned box `u + Π(r₁ e₁, ..., rₙ eₙ)` is the box `T u + Π(r₁ s₁ f₁, ..., rₙ sₙ fₙ)`
with strictly positive side lengths `r_k s_k > 0`.
-/
theorem image_of_svd_aligned_box {n : ℕ}
    (T : V ≃ₗ[𝕜] V)
    (e f : OrthonormalBasis (Fin n) 𝕜 V)
    (s r : Fin n → ℝ)
    (u : V)
    (h_s_pos : ∀ k, 0 < s k)
    (h_r_pos : ∀ k, 0 < r k)
    (h_svd : ∀ w : V, T w = ∑ k, ((s k : 𝕜) * ⟪w, e k⟫_𝕜) • f k) :
    (∀ k, 0 < r k * s k) ∧
      T '' translatedParallelepiped (𝕜 := 𝕜) u (fun k => (r k : 𝕜) • e k) =
        translatedParallelepiped (𝕜 := 𝕜) (T u) (fun k => ((r k * s k : ℝ) : 𝕜) • f k) := by
  have h_pos_prod : ∀ k, 0 < r k * s k := fun k => mul_pos (h_r_pos k) (h_s_pos k)
  -- Milestone 1: Evaluate `T` on each scaled basis vector `r_k e_k`.
  have h_T_re : ∀ k : Fin n, T ((r k : 𝕜) • e k) = ((r k * s k : ℝ) : 𝕜) • f k := by
    intro k
    rw [h_svd ((r k : 𝕜) • e k)]
    rw [Finset.sum_eq_single k]
    · have h_inner : ⟪(r k : 𝕜) • e k, e k⟫_𝕜 = (r k : 𝕜) := by
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]
        simp
      rw [h_inner]
      congr 1
      push_cast
      ring
    · intro j _ hjk
      have h_orth : ⟪(r k : 𝕜) • e k, e j⟫_𝕜 = 0 := by
        rw [inner_smul_left, e.orthonormal.2 hjk.symm, mul_zero]
      rw [h_orth, mul_zero, zero_smul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  -- Milestone 2: Establish linear independence of `(r₁ e₁, ..., rₙ eₙ)`.
  have h_indep : LinearIndependent 𝕜 (fun k => (r k : 𝕜) • e k) := by
    let u_r : Fin n → 𝕜ˣ := fun k => Units.mk0 (r k : 𝕜) (by exact_mod_cast ne_of_gt (h_r_pos k))
    have h_u : LinearIndependent 𝕜 (u_r • (e.toBasis : Fin n → V)) :=
      e.toBasis.linearIndependent.units_smul u_r
    exact h_u
  -- Milestone 3: Apply the general parallelepiped image theorem.
  have h_img := (image_of_parallelepiped (𝕜 := 𝕜) T u (fun k => (r k : 𝕜) • e k) h_indep).2
  constructor
  · exact h_pos_prod
  · rw [h_img]
    congr 1
    funext k
    exact h_T_re k

end ImageOfParallelepipeds

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `image_of_parallelepiped` are jointly satisfiable on `ℝ²`
by the invertible diagonal scaling `T(x₁, x₂) = (2x₁, 3x₂)`, yielding a non-empty,
non-degenerate translated box.
-/
lemma image_of_parallelepiped_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (u : EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      LinearIndependent ℝ v ∧
      (translatedParallelepiped (𝕜 := ℝ) u v).Nonempty ∧
      T u ≠ u := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![2 * x 0, 3 * x 1]
      invFun := fun x => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![x 0 / 2, x 1 / 3]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring
      left_inv := by
        intro x
        ext i
        fin_cases i <;> simp <;> ring
      right_inv := by
        intro x
        ext i
        fin_cases i <;> (simp; ring) }
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 1]
  refine ⟨T, u, e, e.toBasis.linearIndependent, ?_, ?_⟩
  · refine ⟨u + ∑ k : Fin 2, ((1 / 2 : ℝ) • e k),
      ⟨∑ k : Fin 2, ((1 / 2 : ℝ) • e k), ⟨fun _ => (1 / 2 : ℝ), ?_, rfl⟩, rfl⟩⟩
    intro _
    norm_num
  · intro h_eq
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h_eq
    simp [T, u] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.openParallelepiped_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openParallelepiped_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.image_of_parallelepiped_boundary_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_of_parallelepiped_boundary_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.image_of_parallelepiped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_of_parallelepiped

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.image_of_svd_aligned_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_of_svd_aligned_box

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.image_of_parallelepiped_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_of_parallelepiped_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
