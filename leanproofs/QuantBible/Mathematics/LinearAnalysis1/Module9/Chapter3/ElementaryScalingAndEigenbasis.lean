import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Scaling and Eigenbasis Identities for Operator Determinants

Formalization of `det(I_V) = 1`, `det(λ T) = λ^n det(T)`, `det(λ I_V) = λ^n`,
and `det(T) = λ₁ ⋯ λₙ` for an eigenbasis, together with an explicit witness on `ℝ²`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter3

section ElementaryScalingAndEigenbasis

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- For an alternating `n`-form `α` on `V` and an operator `S : V →ₗ[𝔽] V`,
the pullback `α_S(v₁, ..., vₙ) = α(S v₁, ..., S vₙ)`. -/
def pullbackForm {n : ℕ} (S : V →ₗ[𝔽] V) (α : V [⋀^Fin n]→ₗ[𝔽] 𝔽) :
    V [⋀^Fin n]→ₗ[𝔽] 𝔽 :=
  α.compLinearMap S

/-- Intrinsic characterization of the operator determinant: `d` satisfies
`α_S = d • α` for all top-degree alternating forms `α`. -/
def IsOperatorDet (S : V →ₗ[𝔽] V) (d : 𝔽) : Prop :=
  ∀ α : V [⋀^Fin (Module.finrank 𝔽 V)]→ₗ[𝔽] 𝔽, pullbackForm S α = d • α

/-- Uniqueness of the intrinsic determinant scalar when `V` is finite-dimensional. -/
theorem isOperatorDet_unique [FiniteDimensional 𝔽 V]
    {S : V →ₗ[𝔽] V} {d₁ d₂ : 𝔽}
    (h₁ : IsOperatorDet S d₁) (h₂ : IsOperatorDet S d₂) : d₁ = d₂ := by
  let b : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V := Module.finBasis 𝔽 V
  have h1 := congr_arg (fun f => f b) (h₁ b.det)
  have h2 := congr_arg (fun f => f b) (h₂ b.det)
  have hdet : b.det b = (1 : 𝔽) := b.det_self
  simp only [smul_apply, smul_eq_mul, hdet, mul_one] at h1 h2
  exact h1.symm.trans h2

/-- Step (1): `α_{I_V} = 1 • α` for every alternating form `α`. -/
theorem pullbackForm_id {n : ℕ} (α : V [⋀^Fin n]→ₗ[𝔽] 𝔽) :
    pullbackForm (LinearMap.id : V →ₗ[𝔽] V) α = (1 : 𝔽) • α := by
  ext v
  simp [pullbackForm]

/-- Identity operator determinant: `det(I_V) = 1` in the intrinsic characterization. -/
theorem isOperatorDet_id : IsOperatorDet (LinearMap.id : V →ₗ[𝔽] V) 1 :=
  fun α => pullbackForm_id α

/-- Step (2): `α_{λ T} = (λ^n · det T) • α` for every alternating `n`-form `α`. -/
theorem pullbackForm_smul {n : ℕ} (c : 𝔽) (T : V →ₗ[𝔽] V) (α : V [⋀^Fin n]→ₗ[𝔽] 𝔽) :
    pullbackForm (c • T) α = c ^ n • pullbackForm T α := by
  ext v
  change α (fun i => c • T (v i)) = c ^ n • α (fun i => T (v i))
  rw [α.map_smul_univ (fun _ => c) (fun i => T (v i))]
  simp [Finset.prod_const]

/-- Scalar homogeneity for the intrinsic determinant: `det(λ T) = λ^n · det T`. -/
theorem isOperatorDet_smul {T : V →ₗ[𝔽] V} {d : 𝔽} (c : 𝔽)
    (hT : IsOperatorDet T d) :
    IsOperatorDet (c • T) (c ^ Module.finrank 𝔽 V * d) := by
  intro α
  rw [pullbackForm_smul, hT α, smul_smul]

/-- Scalar multiple of the identity: `det(λ I_V) = λ^n`. -/
theorem isOperatorDet_smul_id (c : 𝔽) :
    IsOperatorDet (c • (LinearMap.id : V →ₗ[𝔽] V)) (c ^ Module.finrank 𝔽 V) := by
  simpa [mul_one] using isOperatorDet_smul c (isOperatorDet_id (𝔽 := 𝔽) (V := V))

/-- Step (3): Eigenbasis product formula for the intrinsic determinant:
if `e` is a basis of eigenvectors of `T` with eigenvalues `lam`, then `det T = ∏ i, lam i`. -/
theorem det_eq_prod_eigenvalues_of_isOperatorDet [FiniteDimensional 𝔽 V]
    {T : V →ₗ[𝔽] V} {d : 𝔽} (hT : IsOperatorDet T d)
    (e : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V)
    (lam : Fin (Module.finrank 𝔽 V) → 𝔽)
    (heig : ∀ i, T (e i) = lam i • e i) :
    d = ∏ i, lam i := by
  have h1 := congr_arg (fun f => f e) (hT e.det)
  have h2 : pullbackForm T e.det e = (∏ i, lam i) * e.det e := by
    change e.det (fun i => T (e i)) = (∏ i, lam i) * e.det e
    have hfun : (fun i => T (e i)) = (fun i => lam i • e i) := funext heig
    rw [hfun, e.det.map_smul_univ lam e, smul_eq_mul]
  have hdet : e.det e = (1 : 𝔽) := e.det_self
  simp only [smul_apply, smul_eq_mul, hdet, mul_one] at h1 h2
  exact h1.symm.trans h2

/-- Mathlib `LinearMap.det` version of the identity operator determinant. -/
theorem det_id_eq_one : LinearMap.det (LinearMap.id : V →ₗ[𝔽] V) = 1 :=
  LinearMap.det_id

/-- Mathlib `LinearMap.det` version of scalar homogeneity. -/
theorem det_smul_eq_pow_mul [FiniteDimensional 𝔽 V] (c : 𝔽) (T : V →ₗ[𝔽] V) :
    LinearMap.det (c • T) = c ^ Module.finrank 𝔽 V * LinearMap.det T :=
  LinearMap.det_smul c T

/-- Mathlib `LinearMap.det` version of `det(λ I_V) = λ^n`. -/
theorem det_smul_id_eq_pow [FiniteDimensional 𝔽 V] (c : 𝔽) :
    LinearMap.det (c • (LinearMap.id : V →ₗ[𝔽] V)) = c ^ Module.finrank 𝔽 V := by
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- Mathlib `LinearMap.det` version of the eigenbasis product formula. -/
theorem det_eq_prod_eigenvalues [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (e : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V)
    (lam : Fin (Module.finrank 𝔽 V) → 𝔽)
    (heig : ∀ i, T (e i) = lam i • e i) :
    LinearMap.det T = ∏ i, lam i := by
  rw [← LinearMap.det_toMatrix e T]
  have hmat : LinearMap.toMatrix e e T = Matrix.diagonal lam := by
    ext i j
    simp [LinearMap.toMatrix_apply, heig, Matrix.diagonal_apply, e.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hmat, Matrix.det_diagonal]

end ElementaryScalingAndEigenbasis

section NonVacuityWitness

/-- Explicit 2-dimensional witness on `ℝ²`: `T(x₁, x₂) = (2x₁, 3x₂)` and `λ = 5`. -/
noncomputable def witnessT : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x i := if i = 0 then 2 * x 0 else 3 * x 1
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem nonVacuityWitness_id :
    LinearMap.det (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1 :=
  det_id_eq_one

theorem nonVacuityWitness_five_id :
    LinearMap.det ((5 : ℝ) • (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) = 25 := by
  rw [det_smul_id_eq_pow]
  have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hrank]
  norm_num

theorem nonVacuityWitness_T :
    LinearMap.det witnessT = 6 := by
  have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  let e : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).reindex (finCongr hrank.symm)
  let lam : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → ℝ :=
    fun i => if (finCongr hrank i) = 0 then 2 else 3
  have heig : ∀ i, witnessT (e i) = lam i • e i := by
    intro i
    ext j
    simp only [witnessT, e, lam, LinearMap.coe_mk, AddHom.coe_mk,
      Module.Basis.reindex_apply, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, finCongr_symm_apply, finCongr_apply]
    generalize Fin.cast hrank i = k
    fin_cases k <;> fin_cases j <;> simp
  rw [det_eq_prod_eigenvalues witnessT e lam heig]
  have : ∏ i : Fin (Module.finrank ℝ (Fin 2 → ℝ)), lam i =
      ∏ j : Fin 2, (if j = 0 then (2 : ℝ) else 3) := by
    refine Fintype.prod_equiv (finCongr hrank) _ _ fun i => rfl
  rw [this, Fin.prod_univ_two]
  norm_num

theorem nonVacuityWitness_five_T :
    LinearMap.det ((5 : ℝ) • witnessT) = 150 := by
  rw [det_smul_eq_pow_mul, nonVacuityWitness_T]
  have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hrank]
  norm_num

end NonVacuityWitness

end QuantBible.LinearAnalysis1.Module9.Chapter3
