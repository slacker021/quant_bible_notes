import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 4
# Target: Theorem: Albert-Muckenhoupt-Shoda Commutator Characterization of Traceless Operators
# Markdown Proof:
  [[Proof of Albert-Muckenhoupt-Shoda Commutator Characterization of Traceless Operators]]
# Primary Source: A. A. Albert and B. Muckenhoupt, *On matrices of trace zero*,
  Michigan Math. J. 4 (1957), 1-3; K. Shoda, *Einige Sätze über Matrizen*,
  Japan. J. Math. 13 (1936), 361-365
# Signature Fidelity Note: The theorems are stated over an arbitrary characteristic-zero field
  `𝕜` (generalizing `ℝ` and `ℂ`), which captures the exact field property used in the proof.
  Additional Lean-only technical typeclasses: `[DecidableEq]` / `Fintype` / `FiniteDimensional`
  are standard finite-dimensionality and decidability instances.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas

/--
Constructs a pair of matrices whose commutator equals any given matrix with zero diagonal
over a field of characteristic zero.
-/
private lemma matrix_eq_commutator_of_diag_zero
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜)
    (h_diag : ∀ i : Fin n, M i i = 0) :
    ∃ B C : Matrix (Fin n) (Fin n) 𝕜, M = B * C - C * B := by
  let B : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal (fun i : Fin n => (i.val : 𝕜))
  let C : Matrix (Fin n) (Fin n) 𝕜 :=
    fun j k => if j = k then 0 else M j k / ((j.val : 𝕜) - (k.val : 𝕜))
  refine ⟨B, C, ?_⟩
  ext j k
  rw [Matrix.sub_apply]
  change M j k = (Matrix.diagonal (fun i : Fin n => (i.val : 𝕜)) * C) j k -
      (C * Matrix.diagonal (fun i : Fin n => (i.val : 𝕜))) j k
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  dsimp only [C]
  by_cases hjk : j = k
  · subst hjk
    simp [h_diag j]
  · simp only [hjk, ↓reduceIte]
    have h_ne : (j.val : 𝕜) - (k.val : 𝕜) ≠ 0 := by
      intro h_eq
      have h_cast : (j.val : 𝕜) = (k.val : 𝕜) := sub_eq_zero.mp h_eq
      have h_val : j.val = k.val := Nat.cast_injective h_cast
      exact hjk (Fin.ext h_val)
    calc
      M j k = ((j.val : 𝕜) - (k.val : 𝕜)) * (M j k / ((j.val : 𝕜) - (k.val : 𝕜))) :=
        (mul_div_cancel₀ (M j k) h_ne).symm
      _ = (j.val : 𝕜) * (M j k / ((j.val : 𝕜) - (k.val : 𝕜))) -
          M j k / ((j.val : 𝕜) - (k.val : 𝕜)) * (k.val : 𝕜) := by ring

/--
Given a matrix that is not a scalar multiple of the identity, produces a vector `v` such that
`v` and `A.mulVec v` are linearly independent.
-/
private lemma exists_linindep_mulVec_of_not_scalar
    {𝕜 : Type*} [Field 𝕜]
    {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (h_not_scalar : ¬ ∃ c : 𝕜, A = c • (1 : Matrix (Fin n) (Fin n) 𝕜)) :
    ∃ v : Fin n → 𝕜, LinearIndependent 𝕜 ![v, A.mulVec v] := by
  classical
  by_contra h_all
  push Not at h_all
  -- Every nonzero vector is an eigenvector of A.
  have h_eig : ∀ v : Fin n → 𝕜, v ≠ 0 → ∃ c : 𝕜, A.mulVec v = c • v := by
    intro v hv
    have h_dep : ¬ LinearIndependent 𝕜 ![v, A.mulVec v] := h_all v
    rw [Fintype.not_linearIndependent_iff] at h_dep
    rcases h_dep with ⟨g, h_sum, ⟨i, hi⟩⟩
    rw [Fin.sum_univ_two] at h_sum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h_sum
    have hg1 : g 1 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at h_sum
      have hg0 : g 0 = 0 := (smul_eq_zero.mp h_sum).resolve_right hv
      fin_cases i
      · exact hi hg0
      · exact hi h0
    refine ⟨-(g 0 / g 1), ?_⟩
    have h1 : g 1 • A.mulVec v = -(g 0 • v) := eq_neg_of_add_eq_zero_right h_sum
    calc
      A.mulVec v = (g 1)⁻¹ • (g 1 • A.mulVec v) := by rw [inv_smul_smul₀ hg1]
      _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [h1]
      _ = (-(g 0 / g 1)) • v := by
        rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  -- Pick a nonzero standard basis vector e0 and its eigenvalue c.
  let e0 : Fin n → 𝕜 := Pi.single ⟨0, hn⟩ 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congr_fun h ⟨0, hn⟩
    simp [e0] at this
  rcases h_eig e0 he0_ne with ⟨c, hc⟩
  -- Show every vector v satisfies A.mulVec v = c • v.
  have h_all_eq : ∀ v : Fin n → 𝕜, A.mulVec v = c • v := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · rcases h_eig v hv with ⟨d, hd⟩
      by_cases h_li : LinearIndependent 𝕜 ![e0, v]
      · have h_sum_ne : e0 + v ≠ 0 := by
          intro h0
          have h_pair := (Fintype.linearIndependent_iff.mp h_li) (fun _ => (1 : 𝕜)) (by
            rw [Fin.sum_univ_two]
            simpa using h0) 0
          exact one_ne_zero h_pair
        rcases h_eig (e0 + v) h_sum_ne with ⟨e, he⟩
        have h_eq : (c - e) • e0 + (d - e) • v = 0 := by
          have : c • e0 + d • v = e • e0 + e • v := by
            simpa [Matrix.mulVec_add, hc, hd, smul_add] using he
          rw [sub_smul, sub_smul]
          abel_nf at this ⊢
          linear_combination this
        have h_lin := Fintype.linearIndependent_iff.mp h_li ![c - e, d - e] (by
          rw [Fin.sum_univ_two]
          simpa using h_eq)
        have hdc : d = c := by
          have h1 : c - e = 0 := h_lin 0
          have h2 : d - e = 0 := h_lin 1
          exact (sub_eq_zero.mp h2).trans (sub_eq_zero.mp h1).symm
        rw [hd, hdc]
      · -- v is a nonzero scalar multiple of e0.
        rw [Fintype.not_linearIndependent_iff] at h_li
        rcases h_li with ⟨g, h_sum, ⟨i, hi⟩⟩
        rw [Fin.sum_univ_two] at h_sum
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h_sum
        have hg1 : g 1 ≠ 0 := by
          intro h0
          rw [h0, zero_smul, add_zero] at h_sum
          have hg0 : g 0 = 0 := (smul_eq_zero.mp h_sum).resolve_right he0_ne
          fin_cases i
          · exact hi hg0
          · exact hi h0
        have hv_eq : v = (-(g 0 / g 1)) • e0 := by
          have h1 : g 1 • v = -(g 0 • e0) := eq_neg_of_add_eq_zero_right h_sum
          calc
            v = (g 1)⁻¹ • (g 1 • v) := by rw [inv_smul_smul₀ hg1]
            _ = (g 1)⁻¹ • (-(g 0 • e0)) := by rw [h1]
            _ = (-(g 0 / g 1)) • e0 := by
              rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
        rw [hv_eq, Matrix.mulVec_smul, hc, smul_comm]
  apply h_not_scalar
  refine ⟨c, ?_⟩
  ext i j
  have h := congr_fun (h_all_eq (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using h

/--
Relates the matrix representations of an endomorphism in two bases via the change-of-basis
matrices.
-/
private lemma toMatrix_change_basis
    {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ} (b b0 : Module.Basis (Fin n) 𝕜 V) (f : Module.End 𝕜 V) :
    LinearMap.toMatrix b b f =
      b.toMatrix b0 * LinearMap.toMatrix b0 b0 f * b0.toMatrix b := by
  rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b b0,
      ← LinearMap.toMatrix_id_eq_basis_toMatrix b0 b,
      ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  simp

/--
Every traceless square matrix over a field of characteristic zero is similar to a matrix
whose main diagonal entries are all zero.
-/
private lemma matrix_exists_similar_diag_zero
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜),
      Matrix.trace A = 0 →
      ∃ P : (Matrix (Fin n) (Fin n) 𝕜)ˣ,
        ∀ i : Fin n, ((↑P⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * A * (↑P : Matrix (Fin n) (Fin n) 𝕜)) i i = 0
  | 0, _, _ => ⟨1, fun i => i.elim0⟩
  | 1, A, h_tr => by
    refine ⟨1, fun i => ?_⟩
    fin_cases i
    simpa [Matrix.trace] using h_tr
  | m + 2, A, h_tr => by
    classical
    by_cases h_scalar : ∃ c : 𝕜, A = c • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜)
    · -- Subcase 2a: A is a scalar multiple of the identity.
      rcases h_scalar with ⟨c, rfl⟩
      have h_mul : (m + 2 : 𝕜) * c = 0 := by
        simpa [Matrix.trace, Matrix.trace_smul, mul_comm] using h_tr
      have h_ne : (m + 2 : 𝕜) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
      have hc : c = 0 := (mul_eq_zero.mp h_mul).resolve_left h_ne
      subst hc
      exact ⟨1, fun i => by simp⟩
    · -- Subcase 2b: A is not a scalar multiple of the identity.
      have h_li : ∃ v : Fin (m + 2) → 𝕜, LinearIndependent 𝕜 ![v, A.mulVec v] :=
        exists_linindep_mulVec_of_not_scalar (by omega) A h_scalar
      rcases h_li with ⟨v, hv⟩
      -- Extend the linearly independent pair (v, A.mulVec v) to a basis of Fin (m + 2) → 𝕜
      -- via a direct-sum complement of span {v, A.mulVec v}.
      let b_sub : Module.Basis (Fin 2) 𝕜 (Submodule.span 𝕜 (Set.range ![v, A.mulVec v])) :=
        Module.Basis.span hv
      have h_span_rank : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range ![v, A.mulVec v])) = 2 := by
        rw [finrank_span_eq_card hv, Fintype.card_fin]
      obtain ⟨U, hU⟩ := Submodule.exists_isCompl (Submodule.span 𝕜 (Set.range ![v, A.mulVec v]))
      have hU_rank : Module.finrank 𝕜 U = m := by
        have h_add := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span 𝕜 (Set.range ![v, A.mulVec v])) U
        rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero,
            Module.finrank_fin_fun, h_span_rank] at h_add
        omega
      let bU : Module.Basis (Fin m) 𝕜 U := Module.finBasisOfFinrankEq 𝕜 U hU_rank
      -- Combine b_sub and bU into a basis b of Fin (m + 2) → 𝕜.
      let e_sum : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
        (finSumFinEquiv).trans (finCongr (by omega))
      let b_sum : Module.Basis (Fin 2 ⊕ Fin m) 𝕜 (Fin (m + 2) → 𝕜) :=
        (b_sub.prod bU).map (Submodule.prodEquivOfIsCompl _ _ hU)
      let b : Module.Basis (Fin (m + 2)) 𝕜 (Fin (m + 2) → 𝕜) := b_sum.reindex e_sum
      -- Verify b 0 = v and b 1 = A.mulVec v.
      have h0 : e_sum.symm 0 = Sum.inl 0 := by
        apply e_sum.injective
        rw [e_sum.apply_symm_apply]
        ext; simp [e_sum, finSumFinEquiv, finCongr]
      have h1 : e_sum.symm 1 = Sum.inl 1 := by
        apply e_sum.injective
        rw [e_sum.apply_symm_apply]
        ext; simp [e_sum, finSumFinEquiv, finCongr]
      have hb0 : b 0 = v := by
        simp [b, h0, b_sum, b_sub, Module.Basis.reindex_apply, Module.Basis.map_apply,
              Module.Basis.prod_apply, Module.Basis.span_apply]
      have hb1 : b 1 = A.mulVec v := by
        simp [b, h1, b_sum, b_sub, Module.Basis.reindex_apply, Module.Basis.map_apply,
              Module.Basis.prod_apply, Module.Basis.span_apply]
      -- Compute the matrix A' of A in basis b.
      let A' : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 :=
        LinearMap.toMatrix b b A.mulVecLin
      -- A' is similar to A via the change-of-basis matrix P0.
      let e_std := Pi.basisFun 𝕜 (Fin (m + 2))
      let P0_mat : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 := e_std.toMatrix b
      let Q0_mat : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 := b.toMatrix e_std
      have hPQ0 : P0_mat * Q0_mat = 1 := Module.Basis.toMatrix_mul_toMatrix_flip e_std b
      have hQP0 : Q0_mat * P0_mat = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b e_std
      let P0 : (Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜)ˣ := ⟨P0_mat, Q0_mat, hPQ0, hQP0⟩
      have hA'_eq : A' = (↑P0⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜) * A * (↑P0 : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜) := by
        have h1 : A = LinearMap.toMatrix e_std e_std A.mulVecLin := by
          ext i j
          simp [e_std, Matrix.mulVec_single]
        rw [h1]
        change LinearMap.toMatrix b b A.mulVecLin =
          b.toMatrix e_std * LinearMap.toMatrix e_std e_std A.mulVecLin * e_std.toMatrix b
        rw [toMatrix_change_basis b e_std]
      -- Show A' 0 0 = 0 because A.mulVec (b 0) = b 1.
      have hA'00 : A' 0 0 = 0 := by
        dsimp only [A']
        rw [LinearMap.toMatrix_apply]
        simp only [Matrix.mulVecLin_apply, hb0, ← hb1, Module.Basis.repr_self, Finsupp.single_apply]
        norm_num
      -- Show trace A' = 0.
      have h_tr_A' : Matrix.trace A' = 0 := by
        rw [hA'_eq, Matrix.trace_mul_comm, ← mul_assoc,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, h_tr]
      -- Take the lower-right (m + 1) × (m + 1) submatrix B.
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := A'.submatrix Fin.succ Fin.succ
      have h_tr_B : Matrix.trace B = 0 := by
        have h_sum : Matrix.trace A' = A' 0 0 + Matrix.trace B := by
          simp [Matrix.trace, Fin.sum_univ_succ, B]
        rw [h_tr_A', hA'00, zero_add] at h_sum
        exact h_sum.symm
      -- Apply the induction hypothesis to B.
      obtain ⟨Q, hQ⟩ := matrix_exists_similar_diag_zero (m + 1) B h_tr_B
      -- Lift Q to a block-diagonal invertible matrix R of size m + 2.
      let R_mat : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 := fun i j =>
        Fin.cases
          (Fin.cases (1 : 𝕜) (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => (↑Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i' j') j)
          i
      let R_inv_mat : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 := fun i j =>
        Fin.cases
          (Fin.cases (1 : 𝕜) (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => (↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i' j') j)
          i
      have hRR : R_mat * R_inv_mat = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [R_mat, R_inv_mat]
        · simp [R_mat, R_inv_mat, (Fin.succ_ne_zero j').symm]
        · simp [R_mat, R_inv_mat, Fin.succ_ne_zero i']
        · have h := congr_fun (congr_fun Q.val_inv i') j'
          rw [Matrix.mul_apply] at h
          simpa [R_mat, R_inv_mat, Matrix.one_apply] using h
      have hR'R : R_inv_mat * R_mat = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [R_mat, R_inv_mat]
        · simp [R_mat, R_inv_mat, (Fin.succ_ne_zero j').symm]
        · simp [R_mat, R_inv_mat, Fin.succ_ne_zero i']
        · have h := congr_fun (congr_fun Q.inv_val i') j'
          rw [Matrix.mul_apply] at h
          simpa [R_mat, R_inv_mat, Matrix.one_apply] using h
      let R : (Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜)ˣ := ⟨R_mat, R_inv_mat, hRR, hR'R⟩
      refine ⟨P0 * R, fun i => ?_⟩
      have h_sim : (↑(P0 * R)⁻¹ : Matrix _ _ 𝕜) * A * (↑(P0 * R) : Matrix _ _ 𝕜) =
          R_inv_mat * A' * R_mat := by
        rw [hA'_eq]
        simp [P0, R, mul_assoc]
      rw [h_sim]
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [R_mat, R_inv_mat, hA'00]
      · have h_diag_i := hQ i'
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [R_mat, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
        simp_rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [R_inv_mat, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, B] using h_diag_i

-- Zone 5: Primary Target Theorems

/--
Establishes the Albert-Muckenhoupt-Shoda characterization for square matrices over a
characteristic-zero field: vanishing trace, being a commutator, and being similar to a
matrix with zero main diagonal are mutually equivalent.
-/
theorem albert_muckenhoupt_shoda_matrix
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (Matrix.trace A = 0 ↔ ∃ B C : Matrix (Fin n) (Fin n) 𝕜, A = B * C - C * B) ∧
    (Matrix.trace A = 0 ↔
      ∃ P : (Matrix (Fin n) (Fin n) 𝕜)ˣ,
        ∀ i : Fin n,
          ((↑P⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * A * (↑P : Matrix (Fin n) (Fin n) 𝕜)) i i = 0) := by
  have h21 : (∃ B C : Matrix (Fin n) (Fin n) 𝕜, A = B * C - C * B) → Matrix.trace A = 0 := by
    rintro ⟨B, C, rfl⟩
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have h13 : Matrix.trace A = 0 →
      ∃ P : (Matrix (Fin n) (Fin n) 𝕜)ˣ,
        ∀ i : Fin n,
          ((↑P⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * A * (↑P : Matrix (Fin n) (Fin n) 𝕜)) i i = 0 :=
    matrix_exists_similar_diag_zero n A
  have h32 : (∃ P : (Matrix (Fin n) (Fin n) 𝕜)ˣ,
        ∀ i : Fin n,
          ((↑P⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * A * (↑P : Matrix (Fin n) (Fin n) 𝕜)) i i = 0) →
      ∃ B C : Matrix (Fin n) (Fin n) 𝕜, A = B * C - C * B := by
    rintro ⟨P, hP⟩
    set M := (↑P⁻¹ : Matrix (Fin n) (Fin n) 𝕜) * A * (↑P : Matrix (Fin n) (Fin n) 𝕜)
    obtain ⟨B0, C0, hM⟩ := matrix_eq_commutator_of_diag_zero M hP
    refine ⟨(↑P : Matrix _ _ 𝕜) * B0 * (↑P⁻¹ : Matrix _ _ 𝕜),
            (↑P : Matrix _ _ 𝕜) * C0 * (↑P⁻¹ : Matrix _ _ 𝕜), ?_⟩
    have hA_eq : A = (↑P : Matrix _ _ 𝕜) * M * (↑P⁻¹ : Matrix _ _ 𝕜) := by
      simp [M, mul_assoc]
    rw [hA_eq, hM]
    simp [mul_sub, sub_mul, mul_assoc]
  exact ⟨⟨fun h => h32 (h13 h), h21⟩, ⟨h13, fun h => h21 (h32 h)⟩⟩

/--
Establishes the Albert-Muckenhoupt-Shoda characterization for linear operators on a
finite-dimensional vector space over a characteristic-zero field: vanishing trace,
being a commutator, and admitting an ordered basis in which the matrix representation
has zero main diagonal are mutually equivalent.
-/
theorem albert_muckenhoupt_shoda_operator
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : Module.End 𝕜 V) :
    (LinearMap.trace 𝕜 V T = 0 ↔ ∃ X Y : Module.End 𝕜 V, T = X * Y - Y * X) ∧
    (LinearMap.trace 𝕜 V T = 0 ↔
      ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
        ∀ i : Fin (Module.finrank 𝕜 V), LinearMap.toMatrix b b T i i = 0) := by
  let b0 : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V := Module.finBasis 𝕜 V
  let A : Matrix (Fin (Module.finrank 𝕜 V)) (Fin (Module.finrank 𝕜 V)) 𝕜 :=
    LinearMap.toMatrix b0 b0 T
  have h_tr_eq : LinearMap.trace 𝕜 V T = Matrix.trace A :=
    LinearMap.trace_eq_matrix_trace 𝕜 b0 T
  have h_mat := albert_muckenhoupt_shoda_matrix A
  constructor
  · rw [h_tr_eq, h_mat.1]
    constructor
    · rintro ⟨B, C, hA⟩
      let X := Matrix.toLin b0 b0 B
      let Y := Matrix.toLin b0 b0 C
      refine ⟨X, Y, ?_⟩
      apply (LinearMap.toMatrix b0 b0).injective
      change A = LinearMap.toMatrix b0 b0 (X * Y - Y * X)
      rw [hA]
      simp [X, Y, LinearMap.toMatrix_mul, map_sub]
    · rintro ⟨X, Y, rfl⟩
      refine ⟨LinearMap.toMatrix b0 b0 X, LinearMap.toMatrix b0 b0 Y, ?_⟩
      simp [A, LinearMap.toMatrix_mul, map_sub]
  · rw [h_tr_eq, h_mat.2]
    constructor
    · rintro ⟨P, hP⟩
      let e := Matrix.toLinAlgEquiv b0
      let b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V :=
        b0.map (LinearEquiv.ofLinearMap (e (↑P : Matrix _ _ 𝕜)) (e (↑P⁻¹ : Matrix _ _ 𝕜))
          (by change e (↑P : Matrix _ _ 𝕜) * e (↑P⁻¹ : Matrix _ _ 𝕜) = 1
              rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
          (by change e (↑P⁻¹ : Matrix _ _ 𝕜) * e (↑P : Matrix _ _ 𝕜) = 1
              rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]))
      refine ⟨b, fun i => ?_⟩
      have h_eq : LinearMap.toMatrix b b T =
          (↑P⁻¹ : Matrix _ _ 𝕜) * A * (↑P : Matrix _ _ 𝕜) := by
        rw [toMatrix_change_basis b b0]
        have hb_b0 : b.toMatrix b0 = (↑P⁻¹ : Matrix _ _ 𝕜) := by
          ext r c
          simp [b, Module.Basis.toMatrix_apply, e, Finsupp.single_apply]
        have hb0_b : b0.toMatrix b = (↑P : Matrix _ _ 𝕜) := by
          ext r c
          simp [b, Module.Basis.toMatrix_apply, e, Finsupp.single_apply]
        rw [hb_b0, hb0_b]
      rw [h_eq]
      exact hP i
    · rintro ⟨b, hb⟩
      let P0_mat := b0.toMatrix b
      let Q0_mat := b.toMatrix b0
      let P : (Matrix (Fin (Module.finrank 𝕜 V)) (Fin (Module.finrank 𝕜 V)) 𝕜)ˣ :=
        ⟨P0_mat, Q0_mat,
          Module.Basis.toMatrix_mul_toMatrix_flip b0 b,
          Module.Basis.toMatrix_mul_toMatrix_flip b b0⟩
      refine ⟨P, fun i => ?_⟩
      have h_eq : (↑P⁻¹ : Matrix _ _ 𝕜) * A * (↑P : Matrix _ _ 𝕜) = LinearMap.toMatrix b b T := by
        change b.toMatrix b0 * LinearMap.toMatrix b0 b0 T * b0.toMatrix b = LinearMap.toMatrix b b T
        rw [← toMatrix_change_basis b b0]
      rw [h_eq]
      exact hb i

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the Albert-Muckenhoupt-Shoda theorem admits a concrete non-zero traceless
2×2 matrix witness over `ℚ` satisfying all three equivalent conditions simultaneously.
-/
lemma albert_muckenhoupt_shoda_matrix_witness :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℚ),
      A ≠ 0 ∧
      Matrix.trace A = 0 ∧
      A = B * C - C * B ∧
      ∀ i : Fin 2, A i i = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![1, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, 2]]
  let C : Matrix (Fin 2) (Fin 2) ℚ := ![![0, -1], ![1, 0]]
  refine ⟨A, B, C, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congr_fun (congr_fun h 0) 1
    simp [A] at this
  · simp [A, Matrix.trace, Matrix.diag]
  · ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [A, B, C]
  · intro i
    fin_cases i <;> simp [A]

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.albert_muckenhoupt_shoda_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms albert_muckenhoupt_shoda_matrix

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.albert_muckenhoupt_shoda_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms albert_muckenhoupt_shoda_operator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.albert_muckenhoupt_shoda_matrix_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms albert_muckenhoupt_shoda_matrix_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4
