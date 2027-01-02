-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Target: Theorem: Matrix Isomorphism and Dimension of Bilinear Forms
# Markdown Proof: [[Proof of Matrix Isomorphism and Dimension of Bilinear Forms]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Ch. 9 (ISBN 978-3-031-41026-0)
# Signature Fidelity Note: Generalized from ℝ/ℂ to an arbitrary field `F`. The basis
  `(e_1, ..., e_n)` of a finite-dimensional vector space `V` is represented by
  `b : Module.Basis (Fin n) F V`. Additional Lean-only technical typeclasses:
  `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- Using canonical Mathlib types `LinearMap.BilinForm F V` and `Matrix (Fin n) (Fin n) F`.

/--
Maps a bilinear form `β` on `V` to its `n × n` matrix representation `M(β)` with
respect to a basis `b : Module.Basis (Fin n) F V`, defined entrywise by
`M(β)_{j,k} = β(e_j, e_k)`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 9,
Definition of matrix of a bilinear form (ISBN 978-3-031-41026-0).
-/
noncomputable def bilinToMatrix
    {F V : Type*} {n : ℕ}
    [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin n) F V) :
    LinearMap.BilinForm F V →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun β := fun j k => β (b j) (b k)
  map_add' α β := by
    ext j k
    rfl
  map_smul' c β := by
    ext j k
    rfl

/--
Bridge lemma verifying that `bilinToMatrix b` evaluates entrywise on basis pairs
to `β (b j) (b k)`.
-/
lemma bilinToMatrix_apply
    {F V : Type*} {n : ℕ}
    [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin n) F V)
    (β : LinearMap.BilinForm F V)
    (j k : Fin n) :
    bilinToMatrix b β j k = β (b j) (b k) := rfl

/--
Constructs the bilinear form `β_A` on `V` associated to an `n × n` matrix `A`
with respect to a basis `b : Module.Basis (Fin n) F V`, defined by
`β_A(∑_j x_j e_j, ∑_k y_k e_k) = ∑_k ∑_j A_{j,k} x_j y_k`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 9
(ISBN 978-3-031-41026-0).
-/
noncomputable def matrixToBilinFun
    {F V : Type*} {n : ℕ}
    [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin n) F V)
    (A : Matrix (Fin n) (Fin n) F) :
    LinearMap.BilinForm F V where
  toFun u :=
    { toFun := fun v => ∑ k : Fin n, ∑ j : Fin n, A j k * b.repr u j * b.repr v k
      map_add' := fun v w => by
        simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [Finset.mul_sum]
        congr 1; ext k; congr 1; ext j; ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      map_add, Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum]
    congr 1; ext k; congr 1; ext j; ring

/--
The linear map `Ψ : F^{n,n} →ₗ[F] V^{(2)}` sending each matrix `A` to the bilinear
form `matrixToBilinFun b A`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 9
(ISBN 978-3-031-41026-0).
-/
noncomputable def matrixToBilin
    {F V : Type*} {n : ℕ}
    [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin n) F V) :
    Matrix (Fin n) (Fin n) F →ₗ[F] LinearMap.BilinForm F V where
  toFun A := matrixToBilinFun b A
  map_add' A B := by
    ext u v
    simp only [matrixToBilinFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    ext u v
    simp only [matrixToBilinFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum]
    congr 1; ext k; congr 1; ext j; ring

-- Zone 4: Private Algebraic Helper Lemmas
/--
Verifies that `bilinToMatrix b` is a left inverse to `matrixToBilin b`.
-/
private lemma bilinToMatrix_matrixToBilin
    {F V : Type*} {n : ℕ}
    [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin n) F V)
    (A : Matrix (Fin n) (Fin n) F) :
    bilinToMatrix b (matrixToBilin b A) = A := by
  ext j k
  change ∑ s : Fin n, ∑ r : Fin n,
      A r s * (b.repr (b j)) r * (b.repr (b k)) s = A j k
  simp only [Module.Basis.repr_self, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro r _
    simp [Ne.symm hs]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/--
Verifies that `matrixToBilin b` is a left inverse to `bilinToMatrix b`.
-/
private lemma matrixToBilin_bilinToMatrix
    {F V : Type*} {n : ℕ}
    [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin n) F V)
    (β : LinearMap.BilinForm F V) :
    matrixToBilin b (bilinToMatrix b β) = β := by
  ext u v
  change ∑ k : Fin n, ∑ j : Fin n, β (b j) (b k) * b.repr u j * b.repr v k = β u v
  conv_rhs =>
    rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1; ext k
  congr 1; ext j
  ring

-- Zone 5: Primary Target Theorem
/--
Establishes that for a finite-dimensional vector space `V` over a field `F` with
basis `b : Module.Basis (Fin n) F V`, the matrix representation map
`β ↦ M(β)` is a linear isomorphism between `LinearMap.BilinForm F V` and
`Matrix (Fin n) (Fin n) F`.
-/
noncomputable def matrix_isomorphism_bilinear_forms
    {F V : Type*} {n : ℕ}
    [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin n) F V) :
    LinearMap.BilinForm F V ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
  LinearEquiv.ofLinearMap
    (bilinToMatrix b)
    (matrixToBilin b)
    (LinearMap.ext fun A => bilinToMatrix_matrixToBilin b A)
    (LinearMap.ext fun β => matrixToBilin_bilinToMatrix b β)

/--
Establishes that for a finite-dimensional vector space `V` over a field `F`, the
space of bilinear forms on `V` has dimension `(dim V)^2`.
-/
theorem dimension_of_bilinear_forms
    {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Module.finrank F (LinearMap.BilinForm F V) = (Module.finrank F V) ^ 2 := by
  let b := Module.finBasis F V
  -- Milestone 1: Apply the matrix isomorphism `V^{(2)} ≃ₗ[F] F^{n,n}`.
  have h_equiv :
      Module.finrank F (LinearMap.BilinForm F V) =
        Module.finrank F (Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) F) :=
    (matrix_isomorphism_bilinear_forms b).finrank_eq
  -- Milestone 2: Evaluate the dimension of the `n × n` matrix space.
  calc
    Module.finrank F (LinearMap.BilinForm F V)
        = Module.finrank F (Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) F) :=
          h_equiv
    _ = Fintype.card (Fin (Module.finrank F V) × Fin (Module.finrank F V)) :=
          Module.finrank_eq_card_basis
            (Matrix.stdBasis F (Fin (Module.finrank F V)) (Fin (Module.finrank F V)))
    _ = (Module.finrank F V) ^ 2 := by
          simp [sq]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the matrix isomorphism and dimension theorem apply non-trivially
to `V = ℝ^2` with the standard basis and the nonzero matrix
`A = [[1, 2], [0, -3]]`, yielding `bilinToMatrix b (matrixToBilin b A) = A`
and `finrank ℝ (BilinForm ℝ (Fin 2 → ℝ)) = 4`.
-/
lemma matrix_isomorphism_and_dimension_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      A ≠ 0 ∧
      bilinToMatrix b (matrixToBilin b A) = A ∧
      matrixToBilin b A ≠ 0 ∧
      Module.finrank ℝ (LinearMap.BilinForm ℝ (Fin 2 → ℝ)) = 4 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![0, -3]]
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  have h_roundtrip : bilinToMatrix b (matrixToBilin b A) = A :=
    bilinToMatrix_matrixToBilin b A
  have h_A_ne : A ≠ 0 := by
    intro h
    have h00 : A 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by rw [h]
    norm_num [A] at h00
  have h_beta_ne : matrixToBilin b A ≠ 0 := by
    intro h
    apply h_A_ne
    rw [← h_roundtrip, h, map_zero]
  have h_dim : Module.finrank ℝ (LinearMap.BilinForm ℝ (Fin 2 → ℝ)) = 4 := by
    rw [dimension_of_bilinear_forms, Module.finrank_eq_card_basis b]
    norm_num
  exact ⟨A, b, h_A_ne, h_roundtrip, h_beta_ne, h_dim⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.bilinToMatrix_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bilinToMatrix_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.matrix_isomorphism_bilinear_forms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_isomorphism_bilinear_forms

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.dimension_of_bilinear_forms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_bilinear_forms

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.matrix_isomorphism_and_dimension_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_isomorphism_and_dimension_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
