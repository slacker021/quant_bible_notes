-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.ActionOfLinearMapViaMatrixMul

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 4
# Target: Theorem: Matrix-Multiplication Representation of Linear Maps on Column Spaces
# Markdown Proof: [[Proof of Matrix-Multiplication Representation of Linear Maps on Column Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Result 3.66
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary field `F` (covering both `ℝ` and `ℂ`) and arbitrary finite dimensions `m, n : ℕ`
  (the degenerate boundary `m = 0` or `n = 0` is handled uniformly without extra hypotheses).
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

open BigOperators

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (Uses canonical Mathlib types `Module.Basis`, `LinearMap.toMatrix`, and `Matrix` directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Constructs the canonical linear equivalence between column matrices `Matrix (Fin k) (Fin 1) F`
and coordinate tuples `Fin k → F`.
-/
private def colEquiv (F : Type*) [Field F] (k : ℕ) :
    Matrix (Fin k) (Fin 1) F ≃ₗ[F] (Fin k → F) where
  toFun x r := x r 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Matrix.of fun r _ => v r
  left_inv x := by
    ext r c
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    rfl
  right_inv _ := rfl

/--
Constructs the standard column basis of `Matrix (Fin k) (Fin 1) F` by transporting
`Pi.basisFun F (Fin k)` along `colEquiv`.
-/
private noncomputable def stdColBasis (F : Type*) [Field F] (k : ℕ) :
    Module.Basis (Fin k) F (Matrix (Fin k) (Fin 1) F) :=
  (Pi.basisFun F (Fin k)).map (colEquiv F k).symm

/--
Verifies that the coordinate column of any `x : Matrix (Fin k) (Fin 1) F` with respect to
`stdColBasis F k` equals `x` itself.
-/
private lemma stdColBasis_coordCol
    {F : Type*} [Field F] {k : ℕ}
    (x : Matrix (Fin k) (Fin 1) F) :
    (Matrix.of fun r (_ : Fin 1) => (stdColBasis F k).repr x r) = x := by
  ext r c
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  simp [stdColBasis, colEquiv]
  rfl

/--
Verifies that multiplying any matrix `M : Matrix (Fin m) (Fin n) F` on the right by the
`k`-th standard column basis vector extracts the `k`-th column of `M`.
-/
private lemma mul_stdColBasis_apply
    {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (j : Fin m) (k : Fin n) :
    (M * stdColBasis F n k) j 0 = M j k := by
  rw [Matrix.mul_apply]
  have h_entry : ∀ r : Fin n, stdColBasis F n k r 0 = if r = k then (1 : F) else 0 := by
    intro r
    simp only [stdColBasis, Module.Basis.map_apply, Pi.basisFun_apply]
    change (Pi.single k (1 : F) : Fin n → F) r = if r = k then (1 : F) else 0
    simp [Pi.single_apply]
  simp [h_entry]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
For any field `F`, finite dimensions `m, n : ℕ`, and linear map
`T : Matrix (Fin n) (Fin 1) F →ₗ[F] Matrix (Fin m) (Fin 1) F`, there exists a unique matrix
`A : Matrix (Fin m) (Fin n) F` such that `T x = A * x` for every `x : Matrix (Fin n) (Fin 1) F`.
-/
theorem matrix_mul_rep_column_spaces
    {F : Type*} [Field F]
    {m n : ℕ}
    (T : Matrix (Fin n) (Fin 1) F →ₗ[F] Matrix (Fin m) (Fin 1) F) :
    ∃! A : Matrix (Fin m) (Fin n) F,
      ∀ x : Matrix (Fin n) (Fin 1) F, T x = A * x := by
  -- Milestone 1: Introduce the standard column bases and the matrix representation `A`.
  let e_n : Module.Basis (Fin n) F (Matrix (Fin n) (Fin 1) F) := stdColBasis F n
  let e_m : Module.Basis (Fin m) F (Matrix (Fin m) (Fin 1) F) := stdColBasis F m
  let A : Matrix (Fin m) (Fin n) F := LinearMap.toMatrix e_n e_m T
  refine ⟨A, ?_, ?_⟩
  · -- Milestone 2: Establish existence via the matrix-multiplication action theorem.
    intro x
    calc
      T x = (Matrix.of fun j (_ : Fin 1) => e_m.repr (T x) j) :=
        (stdColBasis_coordCol (T x)).symm
      _ = A * (Matrix.of fun k (_ : Fin 1) => e_n.repr x k) :=
        action_of_linear_map_via_matrix_mul e_n e_m T x
      _ = A * x := by rw [stdColBasis_coordCol x]
  · -- Milestone 3: Establish uniqueness by evaluating on each standard basis vector.
    intro B hB
    ext j k
    have h_col : (B * e_n k) j 0 = (A * e_n k) j 0 := by
      have h_Tx : T (e_n k) = A * e_n k := by
        calc
          T (e_n k) = (Matrix.of fun r (_ : Fin 1) => e_m.repr (T (e_n k)) r) :=
            (stdColBasis_coordCol (T (e_n k))).symm
          _ = A * (Matrix.of fun r (_ : Fin 1) => e_n.repr (e_n k) r) :=
            action_of_linear_map_via_matrix_mul e_n e_m T (e_n k)
          _ = A * e_n k := by rw [stdColBasis_coordCol (e_n k)]
      have h_eq : B * e_n k = A * e_n k := (hB (e_n k)).symm.trans h_Tx
      exact congrArg (fun M : Matrix (Fin m) (Fin 1) F => M j 0) h_eq
    calc
      B j k = (B * e_n k) j 0 := (mul_stdColBasis_apply B j k).symm
      _ = (A * e_n k) j 0 := h_col
      _ = A j k := mul_stdColBasis_apply A j k

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem holds on the non-degenerate witness `m = n = 2` over `ℝ` with
`A = !![1, 1; 0, 1]` and `T x = A * x`.
-/
lemma matrix_mul_rep_column_spaces_witness :
    ∃ (T : Matrix (Fin 2) (Fin 1) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 1) ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧
      (∀ x : Matrix (Fin 2) (Fin 1) ℝ, T x = A * x) ∧
      (∃ x : Matrix (Fin 2) (Fin 1) ℝ, T x ≠ 0) ∧
      (∃! A' : Matrix (Fin 2) (Fin 2) ℝ, ∀ x : Matrix (Fin 2) (Fin 1) ℝ, T x = A' * x) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 1
  let T : Matrix (Fin 2) (Fin 1) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 1) ℝ :=
    { toFun := fun x => A * x
      map_add' := fun x y => Matrix.mul_add A x y
      map_smul' := fun c x => by
        simp [Matrix.mul_smul] }
  refine ⟨T, A, ?_, ?_, ?_, ?_⟩
  · intro h_zero
    have h00 : A 0 0 = 0 := congrArg (fun M => M 0 0) h_zero
    norm_num [A] at h00
  · intro x
    rfl
  · refine ⟨Matrix.of fun r _ => if r = 0 then (1 : ℝ) else 0, ?_⟩
    intro h_zero
    have h0 : (T (Matrix.of fun r _ => if r = 0 then (1 : ℝ) else 0)) 0 0 = 0 :=
      congrArg (fun M => M 0 0) h_zero
    simp [T, A, Matrix.mul_apply] at h0
  · exact matrix_mul_rep_column_spaces T

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.matrix_mul_rep_column_spaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_rep_column_spaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.matrix_mul_rep_column_spaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_rep_column_spaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
