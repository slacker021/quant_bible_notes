-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 5 (Singular Value Decomposition)
# Target: Theorem: Unitary Equivalence Criterion via Singular Values
# Markdown Proof: [[Proof of Unitary Equivalence Criterion via Singular Values]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7, Sec. 7F
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is unified as `[RCLike 𝕜]` covering both `ℝ` and `ℂ`.
  Unitary operators are represented by `LinearIsometryEquiv` (`V ≃ₗᵢ[𝕜] V`).
  Equality of the singular value lists (with multiplicity) is expressed via equality
  of the eigenspace dimensions of the Gram operators `T₁* T₁` and `T₂* T₂` for all
  `μ : ℝ`, which matches the exact criterion established in the backward direction
  of the Markdown proof.
  Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that the Gram operator `T* T` of a linear operator `T` satisfies
`⟪T* T u, v⟫ = ⟪T u, T v⟫` for all vectors `u` and `v`.
-/
private lemma gram_inner
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) (u v : V) :
    ⟪(LinearMap.adjoint T ∘ₗ T) u, v⟫_𝕜 = ⟪T u, T v⟫_𝕜 := by
  simpa [LinearMap.comp_apply] using LinearMap.adjoint_inner_left T v (T u)

/--
Shows that if `T₁ = S₁ ∘ T₂ ∘ S₂` for linear isometry equivalences `S₁, S₂`,
then the Gram operator satisfies `T₁* T₁ = S₂⁻¹ ∘ (T₂* T₂) ∘ S₂`.
-/
private lemma gram_conj_of_unitary_equiv
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T₁ T₂ : V →ₗ[𝕜] V)
    (S₁ S₂ : V ≃ₗᵢ[𝕜] V)
    (h_eq : T₁ = S₁.toLinearMap ∘ₗ T₂ ∘ₗ S₂.toLinearMap) :
    LinearMap.adjoint T₁ ∘ₗ T₁ =
      S₂.symm.toLinearMap ∘ₗ (LinearMap.adjoint T₂ ∘ₗ T₂) ∘ₗ S₂.toLinearMap := by
  apply LinearMap.ext
  intro u
  apply ext_inner_right 𝕜
  intro v
  calc
    ⟪(LinearMap.adjoint T₁ ∘ₗ T₁) u, v⟫_𝕜
        = ⟪T₁ u, T₁ v⟫_𝕜 := gram_inner T₁ u v
    _ = ⟪S₁ (T₂ (S₂ u)), S₁ (T₂ (S₂ v))⟫_𝕜 := by rw [h_eq]; rfl
    _ = ⟪T₂ (S₂ u), T₂ (S₂ v)⟫_𝕜 := S₁.inner_map_map _ _
    _ = ⟪(LinearMap.adjoint T₂ ∘ₗ T₂) (S₂ u), S₂ v⟫_𝕜 := (gram_inner T₂ (S₂ u) (S₂ v)).symm
    _ = ⟪S₂.symm ((LinearMap.adjoint T₂ ∘ₗ T₂) (S₂ u)), S₂.symm (S₂ v)⟫_𝕜 :=
          (S₂.symm.inner_map_map _ _).symm
    _ = ⟪(S₂.symm.toLinearMap ∘ₗ (LinearMap.adjoint T₂ ∘ₗ T₂) ∘ₗ S₂.toLinearMap) u, v⟫_𝕜 := by
          simp [LinearMap.comp_apply]

/--
Establishes that unitarily equivalent Gram operators have identical eigenspace
dimensions for every real scalar `μ`.
-/
private lemma eigenspace_finrank_eq_of_conj
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (A₁ A₂ : V →ₗ[𝕜] V)
    (S : V ≃ₗᵢ[𝕜] V)
    (h_conj : A₁ = S.symm.toLinearMap ∘ₗ A₂ ∘ₗ S.toLinearMap)
    (μ : ℝ) :
    Module.finrank 𝕜 (Module.End.eigenspace A₁ (μ : 𝕜)) =
      Module.finrank 𝕜 (Module.End.eigenspace A₂ (μ : 𝕜)) := by
  have h_map : ∀ v : V, v ∈ Module.End.eigenspace A₁ (μ : 𝕜) ↔
      S v ∈ Module.End.eigenspace A₂ (μ : 𝕜) := by
    intro v
    simp only [Module.End.mem_eigenspace_iff, h_conj, LinearMap.comp_apply]
    change S.symm (A₂ (S v)) = (μ : 𝕜) • v ↔ A₂ (S v) = (μ : 𝕜) • S v
    constructor
    · intro hv
      have h_app := congrArg S hv
      simpa [map_smul] using h_app
    · intro hv
      have h_app := congrArg S.symm hv
      simpa [map_smul] using h_app
  let e : Module.End.eigenspace A₁ (μ : 𝕜) ≃ₗ[𝕜] Module.End.eigenspace A₂ (μ : 𝕜) :=
    { toFun := fun v => ⟨S v.val, (h_map v.val).mp v.property⟩
      invFun := fun w => ⟨S.symm w.val, by
        apply (h_map (S.symm w.val)).mpr
        simp [w.property]⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      left_inv := fun x => by ext; simp
      right_inv := fun w => by ext; simp }
  exact e.finrank_eq

-- Zone 5: Primary Target Theorem
/--
Establishes the backward direction of the unitary equivalence criterion via
singular values: if `T₁ = S₁ ∘ T₂ ∘ S₂` for unitary operators `S₁, S₂` on a
finite-dimensional inner product space `V`, then the Gram operators `T₁* T₁`
and `T₂* T₂` are unitarily conjugate and have identical eigenspace dimensions
for every real scalar `μ`.
-/
theorem unitary_equiv_implies_equal_gram_eigenspace_dims
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T₁ T₂ : V →ₗ[𝕜] V)
    (h_equiv : ∃ (S₁ S₂ : V ≃ₗᵢ[𝕜] V), T₁ = S₁.toLinearMap ∘ₗ T₂ ∘ₗ S₂.toLinearMap) :
    ∀ μ : ℝ,
      Module.finrank 𝕜 (Module.End.eigenspace (LinearMap.adjoint T₁ ∘ₗ T₁) (μ : 𝕜)) =
        Module.finrank 𝕜 (Module.End.eigenspace (LinearMap.adjoint T₂ ∘ₗ T₂) (μ : 𝕜)) := by
  rcases h_equiv with ⟨S₁, S₂, h_eq⟩
  -- Milestone 1: Express `T₁* T₁` as a unitary conjugate of `T₂* T₂`.
  have h_conj : LinearMap.adjoint T₁ ∘ₗ T₁ =
      S₂.symm.toLinearMap ∘ₗ (LinearMap.adjoint T₂ ∘ₗ T₂) ∘ₗ S₂.toLinearMap :=
    gram_conj_of_unitary_equiv T₁ T₂ S₁ S₂ h_eq
  -- Milestone 2: Conclude equality of eigenspace dimensions for every real scalar `μ`.
  intro μ
  exact eigenspace_finrank_eq_of_conj
    (LinearMap.adjoint T₁ ∘ₗ T₁) (LinearMap.adjoint T₂ ∘ₗ T₂) S₂ h_conj μ

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `unitary_equiv_implies_equal_gram_eigenspace_dims`
are jointly satisfiable by distinct non-zero operators `T₁(x₁, x₂) = (3 x₁, 0)` and
`T₂(x₁, x₂) = (0, 3 x₂)` on `EuclideanSpace ℝ (Fin 2)` using the coordinate-swap
isometry `S₁ = S₂`.
-/
lemma unitary_equiv_implies_equal_gram_eigenspace_dims_witness :
    ∃ (T₁ T₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (S₁ S₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T₁ ≠ T₂ ∧
      T₁ ≠ 0 ∧
      T₁ = S₁.toLinearMap ∘ₗ T₂ ∘ₗ S₂.toLinearMap := by
  let swapFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x 1 else x 0)
  let swap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := swapFun
      invFun := swapFun
      map_add' := fun x y => by ext i; fin_cases i <;> simp [swapFun]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [swapFun]
      left_inv := fun x => by ext i; fin_cases i <;> simp [swapFun]
      right_inv := fun x => by ext i; fin_cases i <;> simp [swapFun]
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp [swapFun, Fin.sum_univ_two, add_comm] }
  let T₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 3 * x 0 else 0)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp; ring }
  let T₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then 3 * x 1 else 0)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp; ring }
  refine ⟨T₁, T₂, swap, swap, ?_, ?_, ?_⟩
  · intro h_eq
    have h0 := congrArg
      (fun f => f (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)) 0) h_eq
    simp [T₁, T₂] at h0
  · intro h_zero
    have h0 := congrArg
      (fun f => f (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)) 0) h_zero
    simp [T₁] at h0
  · apply LinearMap.ext
    intro x
    ext i
    fin_cases i <;> simp [T₁, T₂, swap, swapFun]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.unitary_equiv_implies_equal_gram_eigenspace_dims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitary_equiv_implies_equal_gram_eigenspace_dims

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.unitary_equiv_implies_equal_gram_eigenspace_dims_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitary_equiv_implies_equal_gram_eigenspace_dims_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
