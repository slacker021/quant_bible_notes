-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 4
# Target: Theorem: Equivalent Characterizations of Unitary Matrices
# Markdown Proof: [[Proof of Equivalent Characterizations of Unitary Matrices]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
  (Unitary Operators and Isometries), ISBN: 978-3-031-41025-3
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` models the scalar field
  `ℝ` or `ℂ`, and `WithLp.toLp 2` identifies `Fin n → 𝕜` with `EuclideanSpace 𝕜 (Fin n)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module7.Chapter4

open Matrix

-- Zone 4: Private Algebraic Helper Lemmas
/--
Computes the `(j, k)`-entry of `Qᴴ * Q` as the Mathlib Euclidean inner product of the
`j`-th column and `k`-th column of `Q` (conjugate-linear in the first argument).
-/
private lemma conjTranspose_mul_self_apply
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) 𝕜)
    (j k : Fin n) :
    (Qᴴ * Q) j k =
      inner 𝕜
        (WithLp.toLp 2 (fun r : Fin n => Q r j))
        (WithLp.toLp 2 (fun r : Fin n => Q r k)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [mul_comm]

/--
Computes the `(j, k)`-entry of `Q * Qᴴ` as the Mathlib Euclidean inner product of the
`k`-th row and `j`-th row of `Q` (conjugate-linear in the first argument).
-/
private lemma mul_conjTranspose_self_apply
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) 𝕜)
    (j k : Fin n) :
    (Q * Qᴴ) j k =
      inner 𝕜
        (WithLp.toLp 2 (fun m : Fin n => Q k m))
        (WithLp.toLp 2 (fun m : Fin n => Q j m)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

/--
Relates the squared Euclidean norm of `Q *ᵥ v` to the inner product involving `Qᴴ * Q`.
-/
private lemma norm_mulVec_sq_eq_inner
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    ((‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ : 𝕜) ^ 2) =
      inner 𝕜 v (WithLp.toLp 2 ((Qᴴ * Q).mulVec v.ofLp)) := by
  rw [← @inner_self_eq_norm_sq_to_K 𝕜 (EuclideanSpace 𝕜 (Fin n)) _ _ _
        (WithLp.toLp 2 (Q.mulVec v.ofLp))]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

-- Zone 5: Primary Target Theorem
/--
Establishes the equivalence of the four characterizations of a unitary (or orthogonal,
over `ℝ`) square matrix `Q : Matrix (Fin n) (Fin n) 𝕜`:
(a) the columns of `Q` form an orthonormal list in `EuclideanSpace 𝕜 (Fin n)`,
(b) the rows of `Q` form an orthonormal list in `EuclideanSpace 𝕜 (Fin n)`,
(c) multiplication by `Q` preserves the Euclidean norm on `EuclideanSpace 𝕜 (Fin n)`, and
(d) `Qᴴ * Q = 1` and `Q * Qᴴ = 1`.
-/
theorem equivalent_characterizations_of_unitary_matrices
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) 𝕜) :
    let colsOrthonormal : Prop :=
      Orthonormal 𝕜 (fun k : Fin n => WithLp.toLp 2 (fun r : Fin n => Q r k))
    let rowsOrthonormal : Prop :=
      Orthonormal 𝕜 (fun j : Fin n => WithLp.toLp 2 (fun m : Fin n => Q j m))
    let preservesNorm : Prop :=
      ∀ v : EuclideanSpace 𝕜 (Fin n), ‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ = ‖v‖
    let unitaryEq : Prop :=
      Qᴴ * Q = 1 ∧ Q * Qᴴ = 1
    (colsOrthonormal ↔ rowsOrthonormal) ∧
    (rowsOrthonormal ↔ preservesNorm) ∧
    (preservesNorm ↔ unitaryEq) := by
  intro colsOrthonormal rowsOrthonormal preservesNorm unitaryEq
  -- Step 1: (a) => (d)
  have h_a_to_d : colsOrthonormal → unitaryEq := by
    intro h_cols
    have h_left : Qᴴ * Q = 1 := by
      ext j k
      rw [conjTranspose_mul_self_apply]
      rw [orthonormal_iff_ite.mp h_cols j k]
      simp [Matrix.one_apply]
    have h_right : Q * Qᴴ = 1 := mul_eq_one_comm.mp h_left
    exact ⟨h_left, h_right⟩
  -- Step 2: (d) => (c)
  have h_d_to_c : unitaryEq → preservesNorm := by
    intro h_unit v
    have h_sq_k :
        ((‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ : 𝕜) ^ 2) = ((‖v‖ : 𝕜) ^ 2) := by
      calc
        ((‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ : 𝕜) ^ 2)
            = inner 𝕜 v (WithLp.toLp 2 ((Qᴴ * Q).mulVec v.ofLp)) :=
                norm_mulVec_sq_eq_inner Q v
        _ = inner 𝕜 v (WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) 𝕜).mulVec v.ofLp)) := by
              rw [h_unit.1]
        _ = inner 𝕜 v v := by simp
        _ = (‖v‖ : 𝕜) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v
    have h_sq : ‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      exact_mod_cast h_sq_k
    have h_lhs_nonneg : 0 ≤ ‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ := norm_nonneg _
    have h_rhs_nonneg : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith
  -- Step 3: (c) => (a)
  have h_c_to_a : preservesNorm → colsOrthonormal := by
    intro h_norm
    let e : Fin n → EuclideanSpace 𝕜 (Fin n) :=
      fun k => WithLp.toLp 2 (Pi.single k 1)
    have h_e_ortho : Orthonormal 𝕜 e := by
      rw [orthonormal_iff_ite]
      intro i j
      simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, eq_comm]
    let T : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      { toFun := fun v => WithLp.toLp 2 (Q.mulVec v.ofLp)
        map_add' := fun u v => by
          ext i
          simp [Matrix.mulVec_add]
        map_smul' := fun c v => by
          ext i
          simp [Matrix.mulVec_smul]
        norm_map' := h_norm }
    have h_inner_eq : ∀ u v : EuclideanSpace 𝕜 (Fin n),
        inner 𝕜 (WithLp.toLp 2 (Q.mulVec u.ofLp)) (WithLp.toLp 2 (Q.mulVec v.ofLp)) =
          inner 𝕜 u v :=
      fun u v => T.inner_map_map u v
    dsimp only [colsOrthonormal]
    rw [orthonormal_iff_ite]
    intro k j
    have h_col_k :
        WithLp.toLp 2 (fun r : Fin n => Q r k) = WithLp.toLp 2 (Q.mulVec (e k).ofLp) := by
      ext r
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h_col_j :
        WithLp.toLp 2 (fun r : Fin n => Q r j) = WithLp.toLp 2 (Q.mulVec (e j).ofLp) := by
      ext r
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    calc
      inner 𝕜
          (WithLp.toLp 2 (fun r : Fin n => Q r k))
          (WithLp.toLp 2 (fun r : Fin n => Q r j))
          = inner 𝕜 (WithLp.toLp 2 (Q.mulVec (e k).ofLp)) (WithLp.toLp 2 (Q.mulVec (e j).ofLp)) := by
              rw [h_col_k, h_col_j]
      _ = inner 𝕜 (e k) (e j) := h_inner_eq (e k) (e j)
      _ = if k = j then 1 else 0 := orthonormal_iff_ite.mp h_e_ortho k j
  -- Step 4: (d) <=> (b)
  have h_d_to_b : unitaryEq → rowsOrthonormal := by
    intro h_unit
    dsimp only [rowsOrthonormal]
    rw [orthonormal_iff_ite]
    intro j k
    rw [← mul_conjTranspose_self_apply Q k j, h_unit.2, Matrix.one_apply]
    simp [eq_comm]
  have h_b_to_d : rowsOrthonormal → unitaryEq := by
    intro h_rows
    have h_right : Q * Qᴴ = 1 := by
      ext j k
      rw [mul_conjTranspose_self_apply Q j k]
      rw [orthonormal_iff_ite.mp h_rows k j]
      simp [Matrix.one_apply, eq_comm]
    have h_left : Qᴴ * Q = 1 := mul_eq_one_comm.mp h_right
    exact ⟨h_left, h_right⟩
  exact ⟨⟨fun ha => h_d_to_b (h_a_to_d ha), fun hb => h_c_to_a (h_d_to_c (h_b_to_d hb))⟩,
         ⟨fun hb => h_d_to_c (h_b_to_d hb), fun hc => h_d_to_b (h_a_to_d (h_c_to_a hc))⟩,
         ⟨fun hc => h_a_to_d (h_c_to_a hc), h_d_to_c⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the unitary matrix hypotheses are jointly satisfiable on `ℝ²` by
the non-identity quarter-turn rotation matrix `!![0, -1; 1, 0]`.
-/
lemma equivalent_characterizations_of_unitary_matrices_witness :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Q ≠ 1 ∧
      Orthonormal ℝ (fun k : Fin 2 => WithLp.toLp 2 (fun r : Fin 2 => Q r k)) ∧
      Orthonormal ℝ (fun j : Fin 2 => WithLp.toLp 2 (fun m : Fin 2 => Q j m)) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ = ‖v‖) ∧
      (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  have h_ne : Q ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Q] at h00
  have h_unit : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have h_equiv := equivalent_characterizations_of_unitary_matrices Q
  have h_norm := h_equiv.2.2.mpr h_unit
  have h_rows := h_equiv.2.1.mpr h_norm
  have h_cols := h_equiv.1.mpr h_rows
  exact ⟨Q, h_ne, h_cols, h_rows, h_norm, h_unit⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter4.equivalent_characterizations_of_unitary_matrices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_unitary_matrices

/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter4.equivalent_characterizations_of_unitary_matrices_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_unitary_matrices_witness

end QuantBible.LinearAnalysis1.Module7.Chapter4
