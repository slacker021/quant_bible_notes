-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 4
# Target: Theorem: Action of a Linear Map via Matrix Multiplication
# Markdown Proof: [[Proof of Action of a Linear Map via Matrix Multiplication]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Result 3.65
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary field `F` (covering both `ℝ` and `ℂ`) and arbitrary finite dimensions `n, m : ℕ`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[AddCommGroup W]`, `[Module F W]`.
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
Expresses the coordinate column of a vector in `W` as a `Matrix (Fin m) (Fin 1) F`
with respect to a basis `bW`.
-/
private def coordCol {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {m : ℕ} (bW : Module.Basis (Fin m) F W) (w : W) : Matrix (Fin m) (Fin 1) F :=
  Matrix.of fun j _ => bW.repr w j

/--
Establishes that the coordinate-column map is additive.
-/
private lemma coordCol_add {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {m : ℕ} (bW : Module.Basis (Fin m) F W) (y z : W) :
    coordCol bW (y + z) = coordCol bW y + coordCol bW z := by
  ext j c
  simp [coordCol]

/--
Establishes that the coordinate-column map preserves scalar multiplication.
-/
private lemma coordCol_smul {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {m : ℕ} (bW : Module.Basis (Fin m) F W) (a : F) (y : W) :
    coordCol bW (a • y) = a • coordCol bW y := by
  ext j c
  simp [coordCol]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
For any linear map `T : V →ₗ[F] W` between finite-dimensional vector spaces with bases
`bV : Module.Basis (Fin n) F V` and `bW : Module.Basis (Fin m) F W`, and any vector `v : V`,
the coordinate column of `T v` equals the matrix product of `LinearMap.toMatrix bV bW T`
with the coordinate column of `v`.
-/
theorem action_of_linear_map_via_matrix_mul
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    {n m : ℕ}
    (bV : Module.Basis (Fin n) F V)
    (bW : Module.Basis (Fin m) F W)
    (T : V →ₗ[F] W)
    (v : V) :
    (Matrix.of fun j (_ : Fin 1) => bW.repr (T v) j) =
      LinearMap.toMatrix bV bW T * (Matrix.of fun k (_ : Fin 1) => bV.repr v k) := by
  -- Milestone 1: Assemble the linearity of the coordinate-column map `M_W`.
  have h_MW_add : ∀ y z : W, coordCol bW (y + z) = coordCol bW y + coordCol bW z :=
    coordCol_add bW
  have h_MW_smul : ∀ (a : F) (y : W), coordCol bW (a • y) = a • coordCol bW y :=
    coordCol_smul bW
  let M_W : W →ₗ[F] Matrix (Fin m) (Fin 1) F :=
    { toFun := coordCol bW
      map_add' := h_MW_add
      map_smul' := h_MW_smul }
  -- Milestone 2: Expand `v` in the basis `bV` and apply `T` using linearity.
  have h_Tv : T v = ∑ k : Fin n, bV.repr v k • T (bV k) := by
    calc
      T v = T (∑ k : Fin n, bV.repr v k • bV k) := by rw [bV.sum_repr v]
      _ = ∑ k : Fin n, T (bV.repr v k • bV k) := map_sum T _ _
      _ = ∑ k : Fin n, bV.repr v k • T (bV k) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        exact T.map_smul (bV.repr v k) (bV k)
  -- Milestone 3: Apply `M_W` and match each entry with matrix multiplication.
  calc
    (Matrix.of fun j (_ : Fin 1) => bW.repr (T v) j)
        = M_W (T v) := rfl
    _ = M_W (∑ k : Fin n, bV.repr v k • T (bV k)) := by rw [h_Tv]
    _ = ∑ k : Fin n, bV.repr v k • M_W (T (bV k)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      exact M_W.map_smul (bV.repr v k) (T (bV k))
    _ = LinearMap.toMatrix bV bW T * (Matrix.of fun k (_ : Fin 1) => bV.repr v k) := by
      ext j c
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
        smul_eq_mul, LinearMap.toMatrix_apply, M_W, coordCol, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `action_of_linear_map_via_matrix_mul` are jointly satisfiable
by the explicit non-degenerate witness on `ℝ²` with `T(x₁, x₂) = (x₁ + x₂, 2 x₂)` and
`v = (3, 1)`.
-/
lemma action_of_linear_map_via_matrix_mul_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
      v ≠ 0 ∧
      T v ≠ 0 ∧
      (Matrix.of fun j (_ : Fin 1) => (Pi.basisFun ℝ (Fin 2)).repr (T v) j) =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) T *
          (Matrix.of fun k (_ : Fin 1) => (Pi.basisFun ℝ (Fin 2)).repr v k) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0 + x 1, 2 * x 1]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro a x
        ext i
        fin_cases i <;> simp <;> ring }
  let v : Fin 2 → ℝ := ![3, 1]
  refine ⟨T, v, ?_, ?_, ?_⟩
  · intro hv
    have h0 := congr_fun hv 0
    simp [v] at h0
  · intro hTv
    have h0 := congr_fun hTv 0
    simp [T, v] at h0
    norm_num at h0
  · exact action_of_linear_map_via_matrix_mul
      (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) T v

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.action_of_linear_map_via_matrix_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms action_of_linear_map_via_matrix_mul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.action_of_linear_map_via_matrix_mul_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms action_of_linear_map_via_matrix_mul_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
