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
# Target: Theorem: Determinant of Unitary and Positive Operators
# Markdown Proof:
  [[Proof of Determinant of Unitary and Positive Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜 ∈ {ℝ, ℂ}` is represented by `[RCLike 𝕜]`.
  `V` is a finite-dimensional inner product space over `𝕜` via
  `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]`.
  Unitary operators satisfy `LinearMap.adjoint S ∘ₗ S = LinearMap.id`.
  Positive operators satisfy `T.IsPositive` (self-adjoint and `0 ≤ re ⟪T v, v⟫`).
  A positive square root `R` of `T` satisfies `R.IsPositive` and `R ∘ₗ R = T`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open scoped ComplexOrder

-- Zone 3: Primary Target Theorems (Determinant of Unitary and Positive Operators)

/--
If `S` is a unitary operator on a finite-dimensional inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`
(i.e. `S* S = I_V`), then `‖det S‖ = 1`.
-/
theorem norm_det_eq_one_of_adjoint_comp_self_eq_id
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (S : V →ₗ[𝕜] V)
    (hS : LinearMap.adjoint S ∘ₗ S = LinearMap.id) :
    ‖LinearMap.det S‖ = 1 := by
  have hdet_adj : LinearMap.det (LinearMap.adjoint S) = starRingEnd 𝕜 (LinearMap.det S) := by
    let b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V := stdOrthonormalBasis 𝕜 V
    rw [← LinearMap.det_toMatrix b.toBasis (LinearMap.adjoint S),
      ← LinearMap.det_toMatrix b.toBasis S,
      LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
    rfl
  have h1 : (1 : 𝕜) = starRingEnd 𝕜 (LinearMap.det S) * LinearMap.det S := by
    calc
      (1 : 𝕜) = LinearMap.det (LinearMap.id : V →ₗ[𝕜] V) := (LinearMap.det_id).symm
      _ = LinearMap.det (LinearMap.adjoint S ∘ₗ S) := by rw [← hS]
      _ = LinearMap.det (LinearMap.adjoint S) * LinearMap.det S := LinearMap.det_comp _ _
      _ = starRingEnd 𝕜 (LinearMap.det S) * LinearMap.det S := by rw [hdet_adj]
  have hnorm_sq : ‖LinearMap.det S‖ ^ 2 = 1 := by
    have hre := congrArg RCLike.re h1
    simp [RCLike.conj_mul] at hre
    linarith [hre]
  have hnonneg : 0 ≤ ‖LinearMap.det S‖ := norm_nonneg _
  nlinarith

/--
If `T` is a positive operator on a finite-dimensional inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`,
then `det T` is a nonnegative real number: `det T = (re (det T) : 𝕜)` and `0 ≤ re (det T)`.
-/
theorem det_eq_ofReal_and_nonneg_of_isPositive
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (hT : T.IsPositive) :
    LinearMap.det T = (RCLike.re (LinearMap.det T) : 𝕜) ∧
    0 ≤ RCLike.re (LinearMap.det T) := by
  let hsymm : T.IsSymmetric := hT.isSymmetric
  let n := Module.finrank 𝕜 V
  let b : OrthonormalBasis (Fin n) 𝕜 V := hsymm.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hsymm.eigenvalues rfl
  have hev_nonneg : ∀ k : Fin n, 0 ≤ ev k := by
    intro k
    have hpos : 0 ≤ RCLike.re (@inner 𝕜 V _ (T (b k)) (b k)) := hT.2 (b k)
    have heig : T (b k) = (ev k : 𝕜) • b k := hsymm.apply_eigenvectorBasis rfl k
    rw [heig, inner_smul_left] at hpos
    have hnorm : @inner 𝕜 V _ (b k) (b k) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
      simp
    rw [hnorm, mul_one] at hpos
    simpa using hpos
  have hdet_eq_prod : LinearMap.det T = ((∏ k : Fin n, ev k : ℝ) : 𝕜) := by
    rw [← LinearMap.det_toMatrix b.toBasis T]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis T =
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
  have hprod_nonneg : 0 ≤ ∏ k : Fin n, ev k :=
    Finset.prod_nonneg fun k _ => hev_nonneg k
  rw [hdet_eq_prod]
  refine ⟨?_, ?_⟩
  · change (algebraMap ℝ 𝕜) (∏ k : Fin n, ev k) =
      (RCLike.re ((algebraMap ℝ 𝕜) (∏ k : Fin n, ev k)) : 𝕜)
    rw [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
  · change 0 ≤ RCLike.re ((algebraMap ℝ 𝕜) (∏ k : Fin n, ev k))
    rw [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
    exact hprod_nonneg

/--
If `T` is a positive operator on a finite-dimensional inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`
and `R` is a positive operator satisfying `R ∘ₗ R = T`, then
`re (det R) = √(re (det T))`.
-/
theorem det_sqrt_eq_sqrt_det_of_isPositive
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T R : V →ₗ[𝕜] V)
    (hR : R.IsPositive)
    (hRsq : R ∘ₗ R = T) :
    RCLike.re (LinearMap.det R) = Real.sqrt (RCLike.re (LinearMap.det T)) := by
  have ⟨hR_real, hR_nonneg⟩ := det_eq_ofReal_and_nonneg_of_isPositive R hR
  have hdet_sq : LinearMap.det R * LinearMap.det R = LinearMap.det T := by
    rw [← hRsq, LinearMap.det_comp]
  have hre_sq : (RCLike.re (LinearMap.det R)) ^ 2 = RCLike.re (LinearMap.det T) := by
    have h := congrArg RCLike.re hdet_sq
    rw [hR_real] at h
    simpa [pow_two] using h
  rw [← hre_sq, Real.sqrt_sq hR_nonneg]

-- Zone 4: Non-Vacuity Witness Lemma
/--
Explicit non-vacuity witness on `V = EuclideanSpace ℝ (Fin 2)` (`n = 2`):
`S₀(z₁, z₂) = (-z₂, z₁)` is unitary with `‖det S₀‖ = 1`,
`T₀(z₁, z₂) = (4z₁, 9z₂)` is positive with `det T₀ = 36 ≥ 0`,
and `R₀(z₁, z₂) = (2z₁, 3z₂)` is positive with `R₀ ∘ₗ R₀ = T₀` and `det R₀ = 6 = √36`.
-/
lemma determinant_of_unitary_and_positive_witness :
    ∃ (S₀ T₀ R₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearMap.adjoint S₀ ∘ₗ S₀ = LinearMap.id ∧
      ‖LinearMap.det S₀‖ = 1 ∧
      T₀.IsPositive ∧
      R₀.IsPositive ∧
      R₀ ∘ₗ R₀ = T₀ ∧
      RCLike.re (LinearMap.det R₀) = Real.sqrt (RCLike.re (LinearMap.det T₀)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let S₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![-x 1, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  let T₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin (Matrix.diagonal ![(4 : ℝ), 9])
  let R₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin (Matrix.diagonal ![(2 : ℝ), 3])
  have hS₀ : LinearMap.adjoint S₀ ∘ₗ S₀ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    change @inner ℝ _ _ (LinearMap.adjoint S₀ (S₀ x)) y = @inner ℝ _ _ x y
    rw [LinearMap.adjoint_inner_left]
    simp [S₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hT₀ : T₀.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [T₀, Matrix.mulVec_diagonal,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · intro x
      simp [T₀, Matrix.mulVec_diagonal,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hR₀ : R₀.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [R₀, Matrix.mulVec_diagonal,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · intro x
      simp [R₀, Matrix.mulVec_diagonal,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hRsq : R₀ ∘ₗ R₀ = T₀ := by
    apply LinearMap.ext
    intro x
    ext i
    fin_cases i <;>
      simp [R₀, T₀, Matrix.mulVec_diagonal] <;> ring
  exact ⟨S₀, T₀, R₀, hS₀,
    norm_det_eq_one_of_adjoint_comp_self_eq_id S₀ hS₀,
    hT₀, hR₀, hRsq,
    det_sqrt_eq_sqrt_det_of_isPositive T₀ R₀ hR₀ hRsq⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 5: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.norm_det_eq_one_of_adjoint_comp_self_eq_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_det_eq_one_of_adjoint_comp_self_eq_id
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_eq_ofReal_and_nonneg_of_isPositive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_eq_ofReal_and_nonneg_of_isPositive
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_sqrt_eq_sqrt_det_of_isPositive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_sqrt_eq_sqrt_det_of_isPositive
end AxiomAudit
