-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Theorem: General Cayley-Hamilton Theorem over ℝ and ℂ
# Markdown Proof:
  [[Proof of General Cayley-Hamilton Theorem over R and C]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝔽 ∈ {ℝ, ℂ}` is modeled via `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`),
  with finite-dimensional vector space `V` (`[AddCommGroup V]`, `[Module 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`) and linear operator `T : V →ₗ[𝕜] V`.
  The characteristic polynomial `q(z) = det(z I_V - T)` is identified with `T.charpoly.eval z`,
  and the conclusion `q(T) = 0` is stated as `Polynomial.aeval T T.charpoly = 0`.
  We also provide explicit specializations for `ℂ` and `ℝ`, the boundary case `finrank 𝕜 V = 0`,
  and the non-vacuity witness `T₀(x₁, x₂) = (-x₂, x₁)` on `ℝ²`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open Polynomial

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
For any `𝕜` with `[RCLike 𝕜]` (in particular `ℝ` or `ℂ`), any finite-dimensional `𝕜`-vector
space `V`, any `T : V →ₗ[𝕜] V`, and any `z : 𝕜`, the characteristic polynomial evaluated at `z`
equals `LinearMap.det (z • LinearMap.id - T)`.
-/
theorem charpoly_eval_eq_det
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (z : 𝕜) :
    T.charpoly.eval z = LinearMap.det (z • LinearMap.id - T) := by
  let b := Module.finBasis 𝕜 V
  rw [← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_id]
  rw [← LinearMap.charpoly_toMatrix T b, Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.scalar_apply]

/--
General Cayley-Hamilton Theorem over `ℝ` and `ℂ` (modeled via `[RCLike 𝕜]`):
Let `V` be a finite-dimensional vector space over `𝕜` and `T : V →ₗ[𝕜] V` a linear operator.
If `q ∈ 𝕜[X]` is the characteristic polynomial of `T` (so `q.eval z = det(z I - T)` for all
`z : 𝕜`), then `q(T) = 0`.
-/
theorem general_cayley_hamilton
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    Polynomial.aeval T T.charpoly = 0 :=
  LinearMap.aeval_self_charpoly T

/--
Complex specialization of the General Cayley-Hamilton Theorem (`𝔽 = ℂ`).
-/
theorem general_cayley_hamilton_complex
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    Polynomial.aeval T T.charpoly = 0 :=
  LinearMap.aeval_self_charpoly T

/--
Real specialization of the General Cayley-Hamilton Theorem (`𝔽 = ℝ`).
-/
theorem general_cayley_hamilton_real
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) :
    Polynomial.aeval T T.charpoly = 0 :=
  LinearMap.aeval_self_charpoly T

/--
Boundary case `finrank 𝕜 V = 0`: `Polynomial.aeval T T.charpoly = 0` holds identically
because `V` is trivial and hence `End_𝕜(V)` is subsingleton.
-/
theorem general_cayley_hamilton_zero_dim
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 V = 0)
    (T : V →ₗ[𝕜] V) :
    Polynomial.aeval T T.charpoly = 0 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hdim
  ext v
  exact Subsingleton.elim _ _

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies the non-vacuity witness `V = ℝ²` (`Fin 2 → ℝ`) with `T₀(x₀, x₁) = (-x₁, x₀)`:
for all `z : ℝ`, `det (z I - T₀) = z² + 1`, and `T₀² + I = 0`.
-/
lemma general_cayley_hamilton_witness :
    let T₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v => ![-v 1, v 0]
        map_add' := by
          intro x y; ext i; fin_cases i <;> simp; ring
        map_smul' := by
          intro c x; ext i; fin_cases i <;> simp }
    (∀ z : ℝ, LinearMap.det (z • LinearMap.id - T₀) = z ^ 2 + 1) ∧
    (T₀ ∘ₗ T₀ + LinearMap.id = 0) ∧
    (Polynomial.aeval T₀ T₀.charpoly = 0) := by
  intro T₀
  refine ⟨?_, ?_, general_cayley_hamilton_real T₀⟩
  · intro z
    let b := Pi.basisFun ℝ (Fin 2)
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [T₀, b]
    ring
  · ext v i
    fin_cases i <;> simp [T₀]

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 7: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.general_cayley_hamilton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_cayley_hamilton
end AxiomAudit
