-- Zone 1: Targeted Imports
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Target: Proposition: Matrix of a Bilinear Form Composed with an Operator
# Markdown Proof: [[Proof of Matrix of a Bilinear Form Composed with an Operator]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 9 (Bilinear Forms)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ or ℂ to any commutative ring / field `F` with
  `[Field F]`. Additional Lean-only technical typeclasses: `[DecidableEq (Fin n)]` is automatic
  for `Fin n`; `[AddCommGroup V]`, `[Module F V]`, and `e : Module.Basis (Fin n) F V` encode
  the finite-dimensional vector space `V` with basis `(e₁, ..., eₙ)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

open Matrix

-- Zone 5: Primary Target Theorem
/--
Establishes the matrix identities for the bilinear forms obtained by composing a
bilinear form `β` with a linear operator `T` on the right (`α(u, v) = β(u, T v)`)
and on the left (`ρ(u, v) = β(T u, v)`), relative to a finite basis `e`.
-/
theorem matrix_of_bilinear_form_composed_with_operator
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (h_dim : 1 ≤ n)
    (e : Module.Basis (Fin n) F V)
    (β : LinearMap.BilinForm F V)
    (T : V →ₗ[F] V) :
    LinearMap.BilinForm.toMatrix e (β.compl₂ T) =
      LinearMap.BilinForm.toMatrix e β * LinearMap.toMatrix e e T ∧
    LinearMap.BilinForm.toMatrix e (LinearMap.comp β T) =
      (LinearMap.toMatrix e e T)ᵀ * LinearMap.BilinForm.toMatrix e β := by
  have _ : 0 < n := lt_of_lt_of_le Nat.zero_lt_one h_dim
  -- Milestone 1: Basis expansion of `T (e r)` in terms of the matrix of `T`.
  have h_Te : ∀ r : Fin n, T (e r) = ∑ m : Fin n, LinearMap.toMatrix e e T m r • e m := by
    intro r
    calc
      T (e r) = ∑ m : Fin n, e.repr (T (e r)) m • e m := (e.sum_repr (T (e r))).symm
      _ = ∑ m : Fin n, LinearMap.toMatrix e e T m r • e m := by
            simp [LinearMap.toMatrix_apply]
  constructor
  · -- Milestone 2: Matrix of `α(u, v) = β(u, T v)`.
    ext j k
    calc
      LinearMap.BilinForm.toMatrix e (β.compl₂ T) j k
          = (β.compl₂ T) (e j) (e k) := LinearMap.BilinForm.toMatrix_apply e (β.compl₂ T) j k
      _ = β (e j) (T (e k)) := rfl
      _ = β (e j) (∑ m : Fin n, LinearMap.toMatrix e e T m k • e m) := by rw [h_Te k]
      _ = ∑ m : Fin n, β (e j) (LinearMap.toMatrix e e T m k • e m) := by
            rw [map_sum]
      _ = ∑ m : Fin n, LinearMap.toMatrix e e T m k • β (e j) (e m) := by
            simp [map_smul]
      _ = ∑ m : Fin n, LinearMap.BilinForm.toMatrix e β j m * LinearMap.toMatrix e e T m k := by
            refine Finset.sum_congr rfl ?_
            intro m _
            rw [smul_eq_mul, mul_comm, LinearMap.BilinForm.toMatrix_apply]
      _ = (LinearMap.BilinForm.toMatrix e β * LinearMap.toMatrix e e T) j k := rfl
  · -- Milestone 3: Matrix of `ρ(u, v) = β(T u, v)`.
    ext j k
    calc
      LinearMap.BilinForm.toMatrix e (LinearMap.comp β T) j k
          = (LinearMap.comp β T) (e j) (e k) :=
            LinearMap.BilinForm.toMatrix_apply e (LinearMap.comp β T) j k
      _ = β (T (e j)) (e k) := rfl
      _ = β (∑ m : Fin n, LinearMap.toMatrix e e T m j • e m) (e k) := by rw [h_Te j]
      _ = ∑ m : Fin n, β (LinearMap.toMatrix e e T m j • e m) (e k) := by
            simp [map_sum]
      _ = ∑ m : Fin n, LinearMap.toMatrix e e T m j • β (e m) (e k) := by
            simp [map_smul]
      _ = ∑ m : Fin n,
            (LinearMap.toMatrix e e T)ᵀ j m * LinearMap.BilinForm.toMatrix e β m k := by
            refine Finset.sum_congr rfl ?_
            intro m _
            rw [smul_eq_mul, Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
      _ = ((LinearMap.toMatrix e e T)ᵀ * LinearMap.BilinForm.toMatrix e β) j k := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `matrix_of_bilinear_form_composed_with_operator` are jointly
satisfiable on `ℝ²` with the standard basis, diagonal bilinear form `β(x, y) = x₁y₁ + 2x₂y₂`,
and swap operator `T(x₁, x₂) = (x₂, x₁)`, yielding the expected non-trivial matrices.
-/
lemma matrix_of_bilinear_form_composed_with_operator_witness :
    ∃ (e : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (β : LinearMap.BilinForm ℝ (Fin 2 → ℝ))
      (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      1 ≤ 2 ∧
      LinearMap.BilinForm.toMatrix e β = !![1, 0; 0, 2] ∧
      LinearMap.toMatrix e e T = !![0, 1; 1, 0] ∧
      LinearMap.BilinForm.toMatrix e (β.compl₂ T) = !![0, 1; 2, 0] ∧
      LinearMap.BilinForm.toMatrix e (LinearMap.comp β T) = !![0, 2; 1, 0] ∧
      LinearMap.BilinForm.toMatrix e (β.compl₂ T) ≠
        LinearMap.BilinForm.toMatrix e (LinearMap.comp β T) := by
  let e : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let β : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
    LinearMap.BilinForm.toMatrix e |>.symm !![1, 0; 0, 2]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.toMatrix e e).symm !![0, 1; 1, 0]
  have hβ : LinearMap.BilinForm.toMatrix e β = !![1, 0; 0, 2] :=
    (LinearMap.BilinForm.toMatrix e).apply_symm_apply _
  have hT : LinearMap.toMatrix e e T = !![0, 1; 1, 0] :=
    (LinearMap.toMatrix e e).apply_symm_apply _
  have h_main := matrix_of_bilinear_form_composed_with_operator (by decide : 1 ≤ 2) e β T
  have hα : LinearMap.BilinForm.toMatrix e (β.compl₂ T) = !![0, 1; 2, 0] := by
    rw [h_main.1, hβ, hT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hρ : LinearMap.BilinForm.toMatrix e (LinearMap.comp β T) = !![0, 2; 1, 0] := by
    rw [h_main.2, hβ, hT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h_neq :
      LinearMap.BilinForm.toMatrix e (β.compl₂ T) ≠
        LinearMap.BilinForm.toMatrix e (LinearMap.comp β T) := by
    rw [hα, hρ]
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num at h01
  exact ⟨e, β, T, by decide, hβ, hT, hα, hρ, h_neq⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.matrix_of_bilinear_form_composed_with_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_of_bilinear_form_composed_with_operator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.matrix_of_bilinear_form_composed_with_operator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_of_bilinear_form_composed_with_operator_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
