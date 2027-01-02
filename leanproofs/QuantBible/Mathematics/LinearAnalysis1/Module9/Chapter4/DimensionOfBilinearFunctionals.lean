-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 4
# Target: Theorem: Dimension of the Vector Space of Bilinear Functionals
# Markdown Proof: [[Proof of Dimension of the Vector Space of Bilinear Functionals]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Ch. 9 (ISBN 978-3-031-41026-0)
# Signature Fidelity Note: Generalized from ℝ/ℂ to an arbitrary field `F`. The space of
  bilinear functionals `B(V, W)` is represented canonically by `V →ₗ[F] W →ₗ[F] F`.
  The bases `(e_1, ..., e_m)` of `V` and `(f_1, ..., f_n)` of `W` are represented by
  `bV : Module.Basis (Fin m) F V` and `bW : Module.Basis (Fin n) F W`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Maps a bilinear functional `β : V →ₗ[F] W →ₗ[F] F` to its `m × n` matrix
representation `M(β)` with respect to bases `bV : Module.Basis (Fin m) F V` and
`bW : Module.Basis (Fin n) F W`, defined entrywise by `M(β)_{j,k} = β(e_j, f_k)`.
-/
noncomputable def bilinFuncToMatrix
    {F V W : Type*} {m n : ℕ}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (bV : Module.Basis (Fin m) F V)
    (bW : Module.Basis (Fin n) F W) :
    (V →ₗ[F] W →ₗ[F] F) →ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun β := fun j k => β (bV j) (bW k)
  map_add' _ _ := by
    ext j k
    rfl
  map_smul' _ _ := by
    ext j k
    rfl

/--
Bridge lemma verifying that `bilinFuncToMatrix bV bW` evaluates entrywise on
basis pairs to `β (bV j) (bW k)`.
-/
lemma bilinFuncToMatrix_apply
    {F V W : Type*} {m n : ℕ}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (bV : Module.Basis (Fin m) F V)
    (bW : Module.Basis (Fin n) F W)
    (β : V →ₗ[F] W →ₗ[F] F)
    (j : Fin m) (k : Fin n) :
    bilinFuncToMatrix bV bW β j k = β (bV j) (bW k) := rfl

/--
Constructs the bilinear functional `β_C` on `V × W` associated to an `m × n`
matrix `C` with respect to bases `bV : Module.Basis (Fin m) F V` and
`bW : Module.Basis (Fin n) F W`, defined by
`β_C(∑_j a_j e_j, ∑_k b_k f_k) = ∑_k ∑_j C_{j,k} a_j b_k`.
-/
noncomputable def matrixToBilinFuncFun
    {F V W : Type*} {m n : ℕ}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (bV : Module.Basis (Fin m) F V)
    (bW : Module.Basis (Fin n) F W)
    (C : Matrix (Fin m) (Fin n) F) :
    V →ₗ[F] W →ₗ[F] F where
  toFun v :=
    { toFun := fun w => ∑ k : Fin n, ∑ j : Fin m, C j k * bV.repr v j * bW.repr w k
      map_add' := fun w₁ w₂ => by
        simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [Finset.mul_sum]
        congr 1; ext k; congr 1; ext j; ring }
  map_add' v₁ v₂ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      map_add, Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum]
    congr 1; ext k; congr 1; ext j; ring

/--
The linear map `Ψ : F^{m,n} →ₗ[F] B(V, W)` sending each matrix `C` to the
bilinear functional `matrixToBilinFuncFun bV bW C`.
-/
noncomputable def matrixToBilinFunc
    {F V W : Type*} {m n : ℕ}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (bV : Module.Basis (Fin m) F V)
    (bW : Module.Basis (Fin n) F W) :
    Matrix (Fin m) (Fin n) F →ₗ[F] (V →ₗ[F] W →ₗ[F] F) where
  toFun C := matrixToBilinFuncFun bV bW C
  map_add' C D := by
    ext v w
    simp only [matrixToBilinFuncFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c C := by
    ext v w
    simp only [matrixToBilinFuncFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum]
    congr 1; ext k; congr 1; ext j; ring

-- Zone 4: Private Algebraic Helper Lemmas
private lemma bilinFuncToMatrix_matrixToBilinFunc
    {F V W : Type*} {m n : ℕ}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (bV : Module.Basis (Fin m) F V)
    (bW : Module.Basis (Fin n) F W)
    (C : Matrix (Fin m) (Fin n) F) :
    bilinFuncToMatrix bV bW (matrixToBilinFunc bV bW C) = C := by
  ext j k
  change ∑ s : Fin n, ∑ r : Fin m,
      C r s * (bV.repr (bV j)) r * (bW.repr (bW k)) s = C j k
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

private lemma matrixToBilinFunc_bilinFuncToMatrix
    {F V W : Type*} {m n : ℕ}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (bV : Module.Basis (Fin m) F V)
    (bW : Module.Basis (Fin n) F W)
    (β : V →ₗ[F] W →ₗ[F] F) :
    matrixToBilinFunc bV bW (bilinFuncToMatrix bV bW β) = β := by
  ext v w
  change ∑ k : Fin n, ∑ j : Fin m, β (bV j) (bW k) * bV.repr v j * bW.repr w k = β v w
  conv_rhs =>
    rw [← bV.sum_repr v, ← bW.sum_repr w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1; ext k
  congr 1; ext j
  ring

-- Zone 5: Primary Target Theorem
/--
Establishes that for finite-dimensional vector spaces `V` and `W` over a field
`F` with bases `bV : Module.Basis (Fin m) F V` and `bW : Module.Basis (Fin n) F W`,
the matrix representation map `β ↦ M(β)` is a linear isomorphism between
`V →ₗ[F] W →ₗ[F] F` and `Matrix (Fin m) (Fin n) F`.
-/
noncomputable def matrix_isomorphism_bilinear_functionals
    {F V W : Type*} {m n : ℕ}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (bV : Module.Basis (Fin m) F V)
    (bW : Module.Basis (Fin n) F W) :
    (V →ₗ[F] W →ₗ[F] F) ≃ₗ[F] Matrix (Fin m) (Fin n) F :=
  LinearEquiv.ofLinearMap
    (bilinFuncToMatrix bV bW)
    (matrixToBilinFunc bV bW)
    (LinearMap.ext fun C => bilinFuncToMatrix_matrixToBilinFunc bV bW C)
    (LinearMap.ext fun β => matrixToBilinFunc_bilinFuncToMatrix bV bW β)

/--
Establishes that for finite-dimensional vector spaces `V` and `W` over a field
`F`, the vector space of bilinear functionals `B(V, W)` has dimension
`(dim V) * (dim W)`.
-/
theorem dimension_of_bilinear_functionals
    {F V W : Type*}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    Module.finrank F (V →ₗ[F] W →ₗ[F] F) = Module.finrank F V * Module.finrank F W := by
  let bV := Module.finBasis F V
  let bW := Module.finBasis F W
  calc
    Module.finrank F (V →ₗ[F] W →ₗ[F] F)
        = Module.finrank F (Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F W)) F) :=
          (matrix_isomorphism_bilinear_functionals bV bW).finrank_eq
    _ = Fintype.card (Fin (Module.finrank F V) × Fin (Module.finrank F W)) :=
          Module.finrank_eq_card_basis
            (Matrix.stdBasis F (Fin (Module.finrank F V)) (Fin (Module.finrank F W)))
    _ = Module.finrank F V * Module.finrank F W := by
          simp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem applies non-trivially to `V = ℝ^2`, `W = ℝ^3` with
the explicit bilinear functional `β₀((x₁, x₂), (y₁, y₂, y₃)) = x₁ y₁ + 2 x₂ y₃`,
which satisfies `β₀ (1, 0) (1, 0, 0) = 1`, `β₀ ≠ 0`, and
`finrank ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ) = 6`.
-/
lemma dimension_of_bilinear_functionals_witness :
    ∃ (β₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ),
      β₀ ![1, 0] ![1, 0, 0] = 1 ∧
      β₀ ≠ 0 ∧
      Module.finrank ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ) = 6 := by
  let C : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, 2]]
  let bV : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let bW : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := Pi.basisFun ℝ (Fin 3)
  let β₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ := matrixToBilinFunc bV bW C
  have h_eval : β₀ ![1, 0] ![1, 0, 0] = 1 := by
    have h00 : β₀ (bV 0) (bW 0) = C 0 0 := by
      have := congr_fun (congr_fun (bilinFuncToMatrix_matrixToBilinFunc bV bW C) 0) 0
      simpa [bilinFuncToMatrix_apply] using this
    have hbV0 : bV 0 = ![1, 0] := by
      ext i; fin_cases i <;> simp [bV, Pi.basisFun_apply]
    have hbW0 : bW 0 = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [bW, Pi.basisFun_apply]
    rw [← hbV0, ← hbW0, h00]
    norm_num [C]
  have h_ne : β₀ ≠ 0 := by
    intro h
    have : β₀ ![1, 0] ![1, 0, 0] = 0 := by simp [h]
    linarith
  have h_dim : Module.finrank ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ) = 6 := by
    rw [dimension_of_bilinear_functionals,
      Module.finrank_eq_card_basis bV,
      Module.finrank_eq_card_basis bW]
    norm_num
  exact ⟨β₀, h_eval, h_ne, h_dim⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.bilinFuncToMatrix_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bilinFuncToMatrix_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.matrix_isomorphism_bilinear_functionals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_isomorphism_bilinear_functionals

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.dimension_of_bilinear_functionals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_bilinear_functionals

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.dimension_of_bilinear_functionals_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_bilinear_functionals_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
