-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Theorem: Singular-Value Product Formula for Determinant Modulus
# Markdown Proof:
  [[Proof of Singular-Value Product Formula for Determinant Modulus]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜 ∈ {ℝ, ℂ}` is represented by `[RCLike 𝕜]`.
  `V` is a finite-dimensional inner product space over `𝕜` via
  `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]`.
  The positive self-adjoint operator `T* T` is `LinearMap.adjoint T ∘ₗ T`.
  The singular values of `T` are the nonnegative square roots `Real.sqrt (ev k)` of the
  eigenvalues `ev k` of `T* T`, counted with multiplicity via `hsymm.eigenvalues rfl`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open scoped ComplexOrder

-- Zone 3: Primary Target Theorems (Singular-Value Product Formula for Determinant Modulus)

/--
Helper: for any linear operator `T` on a finite-dimensional inner product space `V`,
`T* T = LinearMap.adjoint T ∘ₗ T` is positive (hence self-adjoint).
-/
private lemma isPositive_adjoint_comp_self
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    (LinearMap.adjoint T ∘ₗ T).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro x y
    change @inner 𝕜 V _ (LinearMap.adjoint T (T x)) y = @inner 𝕜 V _ x (LinearMap.adjoint T (T y))
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  · intro x
    change 0 ≤ RCLike.re (@inner 𝕜 V _ (LinearMap.adjoint T (T x)) x)
    rw [LinearMap.adjoint_inner_left]
    exact inner_self_nonneg

/--
Step 1 & 2: For any linear operator `T` on a finite-dimensional inner product space `V`
over `𝕜 ∈ {ℝ, ℂ}`,
`‖det T‖ = √(re (det (T* T)))`.
-/
theorem norm_det_eq_sqrt_det_adjoint_comp_self
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    ‖LinearMap.det T‖ = Real.sqrt (RCLike.re (LinearMap.det (LinearMap.adjoint T ∘ₗ T))) := by
  have hdet_adj : LinearMap.det (LinearMap.adjoint T) = starRingEnd 𝕜 (LinearMap.det T) := by
    let b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V := stdOrthonormalBasis 𝕜 V
    rw [← LinearMap.det_toMatrix b.toBasis (LinearMap.adjoint T),
      ← LinearMap.det_toMatrix b.toBasis T,
      LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
    rfl
  have hsq_K : starRingEnd 𝕜 (LinearMap.det T) * LinearMap.det T =
      LinearMap.det (LinearMap.adjoint T ∘ₗ T) := by
    rw [LinearMap.det_comp, hdet_adj]
  have hsq : ‖LinearMap.det T‖ ^ 2 = RCLike.re (LinearMap.det (LinearMap.adjoint T ∘ₗ T)) := by
    have hre := congrArg RCLike.re hsq_K
    rw [RCLike.conj_mul] at hre
    simpa [pow_two] using hre
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/--
Step 3: For any linear operator `T` on a finite-dimensional inner product space `V`
over `𝕜 ∈ {ℝ, ℂ}`, `√(re (det (T* T)))` equals the product of the singular values of `T`,
i.e., `∏ k, √(λ_k)` where `λ_k` are the eigenvalues of `T* T` counted with multiplicity.
-/
theorem sqrt_det_adjoint_comp_self_eq_prod_singular_values
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (hsymm : (LinearMap.adjoint T ∘ₗ T).IsSymmetric) :
    Real.sqrt (RCLike.re (LinearMap.det (LinearMap.adjoint T ∘ₗ T))) =
      ∏ k : Fin (Module.finrank 𝕜 V), Real.sqrt (hsymm.eigenvalues rfl k) := by
  let A := LinearMap.adjoint T ∘ₗ T
  let n := Module.finrank 𝕜 V
  let b : OrthonormalBasis (Fin n) 𝕜 V := hsymm.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hsymm.eigenvalues rfl
  have hpos : A.IsPositive := isPositive_adjoint_comp_self T
  have hev_nonneg : ∀ k : Fin n, 0 ≤ ev k := by
    intro k
    have hk : 0 ≤ RCLike.re (@inner 𝕜 V _ (A (b k)) (b k)) := hpos.2 (b k)
    have heig : A (b k) = (ev k : 𝕜) • b k := hsymm.apply_eigenvectorBasis rfl k
    rw [heig, inner_smul_left] at hk
    have hnorm : @inner 𝕜 V _ (b k) (b k) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
      simp
    rw [hnorm, mul_one] at hk
    simpa using hk
  have hdet_eq_prod : LinearMap.det A = ((∏ k : Fin n, ev k : ℝ) : 𝕜) := by
    rw [← LinearMap.det_toMatrix b.toBasis A]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis A =
        Matrix.diagonal (fun k : Fin n => (ev k : 𝕜)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      have hbj : b.toBasis j = b j := rfl
      rw [hbj, hsymm.apply_eigenvectorBasis rfl j,
        map_smul, Finsupp.smul_apply, smul_eq_mul, ← hbj, b.toBasis.repr_self,
        Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij; simp [ev]
      · have hji : i ≠ j := Ne.symm hij
        simp [hij, hji]
    rw [hmat, Matrix.det_diagonal]
    exact (map_prod (algebraMap ℝ 𝕜) ev Finset.univ).symm
  have hre_det : RCLike.re (LinearMap.det A) = ∏ k : Fin n, ev k := by
    rw [hdet_eq_prod]
    change RCLike.re ((algebraMap ℝ 𝕜) (∏ k : Fin n, ev k)) = ∏ k : Fin n, ev k
    rw [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
  have hprod_eq_sq : ∏ k : Fin n, ev k = (∏ k : Fin n, Real.sqrt (ev k)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun k _ => (Real.sq_sqrt (hev_nonneg k)).symm
  have hprod_nonneg : 0 ≤ ∏ k : Fin n, Real.sqrt (ev k) :=
    Finset.prod_nonneg fun k _ => Real.sqrt_nonneg (ev k)
  change Real.sqrt (RCLike.re (LinearMap.det A)) = ∏ k : Fin n, Real.sqrt (ev k)
  rw [hre_det, hprod_eq_sq, Real.sqrt_sq hprod_nonneg]

/--
Singular-Value Product Formula for Determinant Modulus:
For any linear operator `T` on a finite-dimensional inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`,
`‖det T‖ = ∏ k, s_k`, where `s_k = √(λ_k)` are the singular values of `T`.
-/
theorem norm_det_eq_prod_singular_values
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (hsymm : (LinearMap.adjoint T ∘ₗ T).IsSymmetric) :
    ‖LinearMap.det T‖ =
      ∏ k : Fin (Module.finrank 𝕜 V), Real.sqrt (hsymm.eigenvalues rfl k) := by
  rw [norm_det_eq_sqrt_det_adjoint_comp_self T,
    sqrt_det_adjoint_comp_self_eq_prod_singular_values T hsymm]

-- Zone 4: Non-Vacuity Witness Lemma
/--
Explicit non-vacuity witness on `V = EuclideanSpace ℝ (Fin 2)` (`n = 2`):
`T₀(x₁, x₂) = (3x₂, -2x₁)` has `‖det T₀‖ = 6`, `T₀* T₀(x₁, x₂) = (4x₁, 9x₂)`,
and `‖det T₀‖ = √(det(T₀* T₀)) = ∏ k, s_k`.
-/
lemma singular_value_product_formula_witness :
    ∃ (T₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (hsymm : (LinearMap.adjoint T₀ ∘ₗ T₀).IsSymmetric),
      ‖LinearMap.det T₀‖ = 6 ∧
      Real.sqrt (RCLike.re (LinearMap.det (LinearMap.adjoint T₀ ∘ₗ T₀))) = 6 ∧
      ‖LinearMap.det T₀‖ =
        ∏ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
          Real.sqrt (hsymm.eigenvalues rfl k) := by
  let T₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![3 * x 1, -2 * x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  let hsymm : (LinearMap.adjoint T₀ ∘ₗ T₀).IsSymmetric :=
    (isPositive_adjoint_comp_self T₀).isSymmetric
  have hdet : ‖LinearMap.det T₀‖ = 6 := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis T₀]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis T₀ = !![0, 3; -2, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T₀, LinearMap.toMatrix_apply, b]
    rw [hmat, Matrix.det_fin_two_of]
    norm_num
  have hsqrt_det : Real.sqrt (RCLike.re (LinearMap.det (LinearMap.adjoint T₀ ∘ₗ T₀))) = 6 := by
    rw [← norm_det_eq_sqrt_det_adjoint_comp_self T₀, hdet]
  exact ⟨T₀, hsymm, hdet, hsqrt_det, norm_det_eq_prod_singular_values T₀ hsymm⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 5: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.norm_det_eq_sqrt_det_adjoint_comp_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_det_eq_sqrt_det_adjoint_comp_self
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.sqrt_det_adjoint_comp_self_eq_prod_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_det_adjoint_comp_self_eq_prod_singular_values
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.norm_det_eq_prod_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_det_eq_prod_singular_values
end AxiomAudit
