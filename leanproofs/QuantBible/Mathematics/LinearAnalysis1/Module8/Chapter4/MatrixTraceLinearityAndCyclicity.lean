import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 8 - Operators on Complex Vector Spaces
# Chapter: Chapter 4 - Trace
# Target: Proposition: Linearity and Cyclic Commutativity of the Matrix Trace
# Markdown Proof: [[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
  Section 10A (Trace), Exercise / Properties of Matrix Trace (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜` is generalized via Mathlib's `RCLike 𝕜`, which uniformly covers
  both `ℝ` and `ℂ` with conjugation `starRingEnd 𝕜`, real part `RCLike.re`, and norm `‖·‖`.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4

open BigOperators Matrix

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Part 1 (Additivity): The matrix trace preserves addition of square matrices of any size `n : ℕ`.
-/
theorem trace_add_eq
    {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    (A + B).trace = A.trace + B.trace := by
  calc
    (A + B).trace = ∑ k : Fin n, (A + B) k k := rfl
    _ = ∑ k : Fin n, (A k k + B k k) := rfl
    _ = (∑ k : Fin n, A k k) + ∑ k : Fin n, B k k := Finset.sum_add_distrib
    _ = A.trace + B.trace := rfl

/--
Part 1 (Homogeneity): The matrix trace preserves scalar multiplication of square matrices.
-/
theorem trace_smul_eq
    {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ}
    (c : 𝕜)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (c • A).trace = c * A.trace := by
  calc
    (c • A).trace = ∑ k : Fin n, (c • A) k k := rfl
    _ = ∑ k : Fin n, c * A k k := rfl
    _ = c * ∑ k : Fin n, A k k := (Finset.mul_sum Finset.univ (fun k => A k k) c).symm
    _ = c * A.trace := rfl

/--
Part 2 (Transpose Invariance): The trace of a transpose equals the trace of the original matrix.
-/
theorem trace_transpose_eq
    {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    Aᵀ.trace = A.trace := by
  calc
    Aᵀ.trace = ∑ k : Fin n, Aᵀ k k := rfl
    _ = ∑ k : Fin n, A k k := rfl
    _ = A.trace := rfl

/--
Part 2 (Conjugate Transpose): The trace of a conjugate transpose equals the complex conjugate
of the trace.
-/
theorem trace_conjTranspose_eq
    {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    Aᴴ.trace = starRingEnd 𝕜 A.trace := by
  calc
    Aᴴ.trace = ∑ k : Fin n, Aᴴ k k := rfl
    _ = ∑ k : Fin n, starRingEnd 𝕜 (A k k) := rfl
    _ = starRingEnd 𝕜 (∑ k : Fin n, A k k) := (map_sum (starRingEnd 𝕜) (fun k => A k k) _).symm
    _ = starRingEnd 𝕜 A.trace := rfl

/--
Part 3 (Rectangular Cyclic Commutativity): For any `C ∈ 𝕜^{m,n}` and `D ∈ 𝕜^{n,m}`,
`tr(C * D) = tr(D * C)`.
-/
theorem trace_mul_comm_rect
    {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) 𝕜)
    (D : Matrix (Fin n) (Fin m) 𝕜) :
    (C * D).trace = (D * C).trace := by
  calc
    (C * D).trace = ∑ j : Fin m, ∑ k : Fin n, C j k * D k j := rfl
    _ = ∑ k : Fin n, ∑ j : Fin m, C j k * D k j := Finset.sum_comm
    _ = ∑ k : Fin n, ∑ j : Fin m, D k j * C j k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact mul_comm (C j k) (D k j)
    _ = (D * C).trace := rfl

/--
Part 3 (Multi-Factor Cyclic Invariance): Rotating a finite list of square matrices
preserves the trace of their product.
-/
theorem trace_list_rotate_prod
    {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ}
    (As : List (Matrix (Fin n) (Fin n) 𝕜))
    (r : ℕ) :
    (As.rotate r).prod.trace = As.prod.trace := by
  induction r generalizing As with
  | zero => simp
  | succ r ih =>
    cases As with
    | nil => simp
    | cons A tl =>
      have h_rot : (A :: tl).rotate (r + 1) = (tl ++ [A]).rotate r := by
        simp [List.rotate_cons_succ]
      have h_shift : (tl ++ [A]).prod.trace = (A :: tl).prod.trace := by
        rw [List.prod_append, List.prod_singleton, List.prod_cons]
        exact trace_mul_comm_rect tl.prod A
      calc
        ((A :: tl).rotate (r + 1)).prod.trace
            = ((tl ++ [A]).rotate r).prod.trace := by rw [h_rot]
        _ = (tl ++ [A]).prod.trace := ih (tl ++ [A])
        _ = (A :: tl).prod.trace := h_shift

/--
Part 4 (Frobenius Trace Formula): For any `C ∈ 𝕜^{m,n}`, `tr(Cᴴ * C) = tr(C * Cᴴ)` equals
the sum of squared moduli of the entries of `C`.
-/
theorem trace_conjTranspose_mul_self_eq_sum_norm_sq
    {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) 𝕜) :
    (Cᴴ * C).trace = ∑ j : Fin m, ∑ k : Fin n, ((‖C j k‖ ^ 2 : ℝ) : 𝕜) := by
  have h_cyclic : (Cᴴ * C).trace = (C * Cᴴ).trace := trace_mul_comm_rect Cᴴ C
  calc
    (Cᴴ * C).trace = (C * Cᴴ).trace := h_cyclic
    _ = ∑ j : Fin m, ∑ k : Fin n, C j k * Cᴴ k j := rfl
    _ = ∑ j : Fin m, ∑ k : Fin n, C j k * starRingEnd 𝕜 (C j k) := rfl
    _ = ∑ j : Fin m, ∑ k : Fin n, ((‖C j k‖ ^ 2 : ℝ) : 𝕜) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      simpa [RCLike.ofReal_pow] using RCLike.mul_conj (C j k)

/--
Part 4 (Nonnegativity): The real part of `tr(Cᴴ * C)` is nonnegative for every `C ∈ 𝕜^{m,n}`.
-/
theorem trace_conjTranspose_mul_self_re_nonneg
    {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) 𝕜) :
    0 ≤ RCLike.re (Cᴴ * C).trace := by
  rw [trace_conjTranspose_mul_self_eq_sum_norm_sq]
  simp only [map_sum, RCLike.ofReal_re]
  refine Finset.sum_nonneg fun j _ => ?_
  refine Finset.sum_nonneg fun k _ => ?_
  exact sq_nonneg ‖C j k‖

/--
Part 4 (Positive Definiteness): `tr(Cᴴ * C) = 0` if and only if `C = 0`.
-/
theorem trace_conjTranspose_mul_self_eq_zero_iff
    {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) 𝕜) :
    (Cᴴ * C).trace = 0 ↔ C = 0 := by
  constructor
  · intro h_zero
    have h_re : ∑ j : Fin m, ∑ k : Fin n, ‖C j k‖ ^ 2 = 0 := by
      have h_eq := congr_arg RCLike.re h_zero
      rw [trace_conjTranspose_mul_self_eq_sum_norm_sq] at h_eq
      simpa only [map_sum, RCLike.ofReal_re, map_zero] using h_eq
    have h_outer : ∀ j : Fin m, ∑ k : Fin n, ‖C j k‖ ^ 2 = 0 := by
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        Finset.sum_nonneg fun k _ => sq_nonneg ‖C j k‖)).mp h_re j (Finset.mem_univ j)
    ext j k
    have h_inner : ‖C j k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖C j k‖)).mp
        (h_outer j) k (Finset.mem_univ k)
    have h_norm : ‖C j k‖ = 0 := by nlinarith
    exact norm_eq_zero.mp h_norm
  · intro hC
    subst hC
    simp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the linearity, transpose, conjugate transpose, cyclic commutativity, and
Frobenius norm identities hold simultaneously for explicit non-degenerate complex matrices
with `m = 2`, `n = 3`, and `λ = 2`.
-/
lemma matrix_trace_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ)
      (C : Matrix (Fin 2) (Fin 3) ℂ)
      (D : Matrix (Fin 3) (Fin 2) ℂ)
      (c : ℂ),
      C ≠ 0 ∧
      (A + B).trace = A.trace + B.trace ∧
      (c • A).trace = c * A.trace ∧
      Aᵀ.trace = A.trace ∧
      Aᴴ.trace = starRingEnd ℂ A.trace ∧
      (C * D).trace = (D * C).trace ∧
      (Cᴴ * C).trace = (C * Cᴴ).trace ∧
      0 ≤ RCLike.re (Cᴴ * C).trace := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1 + Complex.I, 2; 0, 3]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![4, 1; 5, 2]
  let C : Matrix (Fin 2) (Fin 3) ℂ := !![1, Complex.I, 0; 0, 0, 2]
  let D : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 2, 1; 0, 1]
  refine ⟨A, B, C, D, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hC
    have h00 : C 0 0 = 0 := by rw [hC]; rfl
    norm_num [C] at h00
  · exact trace_add_eq A B
  · exact trace_smul_eq 2 A
  · exact trace_transpose_eq A
  · exact trace_conjTranspose_eq A
  · exact trace_mul_comm_rect C D
  · exact trace_mul_comm_rect Cᴴ C
  · exact trace_conjTranspose_mul_self_re_nonneg C

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_add_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_add_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_smul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_smul_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_transpose_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_transpose_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_conjTranspose_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_conjTranspose_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_mul_comm_rect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_mul_comm_rect

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_list_rotate_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_list_rotate_prod

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_conjTranspose_mul_self_eq_sum_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_conjTranspose_mul_self_eq_sum_norm_sq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_conjTranspose_mul_self_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_conjTranspose_mul_self_re_nonneg

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_conjTranspose_mul_self_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_conjTranspose_mul_self_eq_zero_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.matrix_trace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_trace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4
