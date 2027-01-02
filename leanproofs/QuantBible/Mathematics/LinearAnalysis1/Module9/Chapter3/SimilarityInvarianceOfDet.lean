-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants of Operators and Matrices
# Target: Theorem: Similarity Invariance of the Operator Determinant
# Markdown Proof:
  [[Proof of Similarity Invariance of the Operator Determinant]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ` with `[Field F]`.
  `V` and `W` are finite-dimensional vector spaces over `F`, `T : V →ₗ[F] V` is a linear
  operator, and `S : W ≃ₗ[F] V` is an invertible linear map (linear equivalence).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[AddCommGroup W]`, `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 3: Pullback of Alternating Top-Degree Forms
/--
Step (1): Given a linear equivalence `S : W ≃ₗ[F] V` and an alternating multilinear form
`τ : AlternatingMap F W F (Fin n)` of degree `n` on `W`, its pullback along `S⁻¹` is the
alternating multilinear form `α : AlternatingMap F V F (Fin n)` defined by
`α(v₁, ..., vₙ) = τ(S⁻¹ v₁, ..., S⁻¹ vₙ)`.
-/
def pullbackAltByEquivSymm
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {n : ℕ} (S : W ≃ₗ[F] V) (τ : AlternatingMap F W F (Fin n)) :
    AlternatingMap F V F (Fin n) :=
  τ.compLinearMap S.symm.toLinearMap

/--
Pointwise evaluation formula for `pullbackAltByEquivSymm`:
`α(v) = τ(S⁻¹ ∘ v)`.
-/
lemma pullbackAltByEquivSymm_apply
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {n : ℕ} (S : W ≃ₗ[F] V) (τ : AlternatingMap F W F (Fin n)) (v : Fin n → V) :
    pullbackAltByEquivSymm S τ v = τ (fun k => S.symm (v k)) :=
  rfl

-- Zone 4: Primary Target Theorem (Similarity Invariance of the Operator Determinant)
/--
Let `F` be a field, `V` and `W` vector spaces over `F`, `T : V →ₗ[F] V` a linear operator,
and `S : W ≃ₗ[F] V` an invertible linear map. Then the operator determinant is invariant under
similarity:
`det(S⁻¹ ∘ T ∘ S) = det(T)`.
-/
theorem similarity_invariance_of_det
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (S : W ≃ₗ[F] V) (T : V →ₗ[F] V) :
    LinearMap.det (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) = LinearMap.det T := by
  exact LinearMap.det_conj T S.symm

/--
Pointwise pullback identity used in the proof: if `α = τ ∘ (S⁻¹)^n` satisfies
`α(T ∘ u) = c * α(u)` for all `u : Fin n → V`, then `τ((S⁻¹TS) ∘ w) = c * τ(w)`
for all `w : Fin n → W`.
-/
lemma pullback_conj_eq_smul
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {n : ℕ} (S : W ≃ₗ[F] V) (T : V →ₗ[F] V) (τ : AlternatingMap F W F (Fin n)) (c : F)
    (hα : ∀ u : Fin n → V,
      pullbackAltByEquivSymm S τ (fun k => T (u k)) = c * pullbackAltByEquivSymm S τ u)
    (w : Fin n → W) :
    τ (fun k => S.symm (T (S (w k)))) = c * τ w := by
  have h := hα (fun k => S (w k))
  simpa [pullbackAltByEquivSymm_apply] using h

-- Zone 5: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-vacuity witness with distinct spaces `W = Fin 2 → ℝ` and `V = ℝ × ℝ`:
`S(a, b) = (a, b)` is a linear equivalence `W ≃ₗ[ℝ] V`, and `T(a, b) = (2a + b, 2b)`
(modeling `p ↦ p' + 2p` on `P₁(ℝ)`) satisfies `det(S⁻¹TS) = 4 = det T`.
-/
theorem similarity_invariance_of_det_witness :
    let S : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun p => ![p.1, p.2]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => by
          ext i
          fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (2 * p.1 + p.2, 2 * p.2)
        map_add' := fun p q => by ext <;> simp <;> ring
        map_smul' := fun c p => by ext <;> simp <;> ring }
    LinearMap.det (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) = 4 ∧
      LinearMap.det T = 4 := by
  intro S T
  have h_sim :
      LinearMap.det (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) = LinearMap.det T :=
    similarity_invariance_of_det S T
  have h_mat :
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) = !![2, 1; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, T] <;> rfl
  have h_det_conj : LinearMap.det (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) = 4 := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), h_mat, Matrix.det_fin_two]
    norm_num
  exact ⟨h_det_conj, h_sim.symm.trans h_det_conj⟩

-- Zone 6: Axiom Guard
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.similarity_invariance_of_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms similarity_invariance_of_det

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
