-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Proposition: Cartesian Decomposition Characterization of Normal Operators
# Markdown Proof: [[Proof of Cartesian Decomposition Characterization of Normal Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 7B
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]` (and `[InnerProductSpace ℂ V]`
  and `[FiniteDimensional ℂ V]` for the complex Cartesian decomposition).
  Note that Mathlib's `LinearMap.adjoint` is a `starRingEnd`-linear equivalence on
  finite-dimensional inner product spaces, and operator composition is written as `A * B`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expands the commutator of the Hermitian and skew-Hermitian parts of an operator
in terms of its self-commutator `T^* T - T T^*`.
-/
private lemma commutator_cartesian_parts
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    ((2 : 𝕜)⁻¹ • (T + LinearMap.adjoint T)) * ((2 : 𝕜)⁻¹ • (T - LinearMap.adjoint T)) -
      ((2 : 𝕜)⁻¹ • (T - LinearMap.adjoint T)) * ((2 : 𝕜)⁻¹ • (T + LinearMap.adjoint T)) =
    (2 : 𝕜)⁻¹ • (LinearMap.adjoint T * T - T * LinearMap.adjoint T) := by
  have h2 : (2 : 𝕜) ≠ 0 := by
    exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)
  have h4 : (2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹ * (2 : 𝕜) = (2 : 𝕜)⁻¹ := by
    field_simp [h2]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub]
  have h_expand :
      (T + LinearMap.adjoint T) * (T - LinearMap.adjoint T) -
        (T - LinearMap.adjoint T) * (T + LinearMap.adjoint T) =
      (2 : 𝕜) • (LinearMap.adjoint T * T - T * LinearMap.adjoint T) := by
    ext v
    simp [mul_sub, sub_mul, add_mul, mul_add, two_smul]
    abel
  rw [h_expand, smul_smul, h4]

-- Zone 5: Primary Target Theorems
/--
Proves the general Cartesian decomposition characterization over `ℝ` or `ℂ`:
a linear operator `T` on a finite-dimensional inner product space is normal
if and only if `T = A + B` for commuting self-adjoint `A` and skew-adjoint `B`.
-/
theorem cartesian_decomposition_normal_general
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    T * LinearMap.adjoint T = LinearMap.adjoint T * T ↔
      ∃ A B : V →ₗ[𝕜] V,
        LinearMap.adjoint A = A ∧
        LinearMap.adjoint B = -B ∧
        A * B = B * A ∧
        T = A + B := by
  have h2 : (2 : 𝕜) ≠ 0 := by
    exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)
  constructor
  · intro h_norm
    let A : V →ₗ[𝕜] V := (2 : 𝕜)⁻¹ • (T + LinearMap.adjoint T)
    let B : V →ₗ[𝕜] V := (2 : 𝕜)⁻¹ • (T - LinearMap.adjoint T)
    refine ⟨A, B, ?_, ?_, ?_, ?_⟩
    · -- Milestone 1: Verify `A` is self-adjoint.
      change LinearMap.adjoint ((2 : 𝕜)⁻¹ • (T + LinearMap.adjoint T)) =
        (2 : 𝕜)⁻¹ • (T + LinearMap.adjoint T)
      rw [map_smulₛₗ, map_add, LinearMap.adjoint_adjoint, add_comm]
      have h_conj : starRingEnd 𝕜 (2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by
        simp [map_inv₀, map_ofNat]
      simp [h_conj]
    · -- Milestone 2: Verify `B` is skew-adjoint.
      change LinearMap.adjoint ((2 : 𝕜)⁻¹ • (T - LinearMap.adjoint T)) =
        -((2 : 𝕜)⁻¹ • (T - LinearMap.adjoint T))
      rw [map_smulₛₗ, map_sub, LinearMap.adjoint_adjoint]
      have h_conj : starRingEnd 𝕜 (2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by
        simp [map_inv₀, map_ofNat]
      simp [h_conj, ← smul_neg]
    · -- Milestone 3: Verify `A` and `B` commute using normality of `T`.
      have h_comm : A * B - B * A = 0 := by
        calc
          A * B - B * A = (2 : 𝕜)⁻¹ • (LinearMap.adjoint T * T - T * LinearMap.adjoint T) :=
            commutator_cartesian_parts T
          _ = (2 : 𝕜)⁻¹ • 0 := by rw [h_norm, sub_self]
          _ = 0 := smul_zero _
      exact sub_eq_zero.mp h_comm
    · -- Milestone 4: Recover `T = A + B`.
      ext v
      simp only [A, B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      rw [← smul_add]
      have h_sum : T v + LinearMap.adjoint T v + (T v - LinearMap.adjoint T v) = (2 : 𝕜) • T v := by
        rw [two_smul]
        abel
      rw [h_sum, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rintro ⟨A, B, hA, hB, hAB, hT⟩
    -- Milestone 5: Recover `T^* = A - B` from `T = A + B`.
    have hTstar : LinearMap.adjoint T = A - B := by
      rw [hT, map_add, hA, hB, sub_eq_add_neg]
    -- Milestone 6: Recover `A` and `B` from `T` and `T^*`.
    have hA_eq : A = (2 : 𝕜)⁻¹ • (T + LinearMap.adjoint T) := by
      ext v
      rw [hTstar, hT]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
      have h_sum : A v + B v + (A v - B v) = (2 : 𝕜) • A v := by
        rw [two_smul]
        abel
      rw [h_sum, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hB_eq : B = (2 : 𝕜)⁻¹ • (T - LinearMap.adjoint T) := by
      ext v
      rw [hTstar, hT]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
      have h_diff : A v + B v - (A v - B v) = (2 : 𝕜) • B v := by
        rw [two_smul]
        abel
      rw [h_diff, smul_smul, inv_mul_cancel₀ h2, one_smul]
    -- Milestone 7: Apply the commutator identity and multiply by `2`.
    have h_zero : (2 : 𝕜)⁻¹ • (LinearMap.adjoint T * T - T * LinearMap.adjoint T) = 0 := by
      calc
        (2 : 𝕜)⁻¹ • (LinearMap.adjoint T * T - T * LinearMap.adjoint T) =
            ((2 : 𝕜)⁻¹ • (T + LinearMap.adjoint T)) * ((2 : 𝕜)⁻¹ • (T - LinearMap.adjoint T)) -
            ((2 : 𝕜)⁻¹ • (T - LinearMap.adjoint T)) * ((2 : 𝕜)⁻¹ • (T + LinearMap.adjoint T)) :=
          (commutator_cartesian_parts T).symm
        _ = A * B - B * A := by rw [← hA_eq, ← hB_eq]
        _ = 0 := sub_eq_zero.mpr hAB
    have h_sub : LinearMap.adjoint T * T - T * LinearMap.adjoint T = 0 := by
      exact (smul_eq_zero.mp h_zero).resolve_left (inv_ne_zero h2)
    exact (sub_eq_zero.mp h_sub).symm

/--
Proves the complex Cartesian decomposition characterization: on a finite-dimensional
complex inner product space, a linear operator `T` is normal if and only if
`T = A + i B₀` for commuting self-adjoint operators `A` and `B₀`.
-/
theorem cartesian_decomposition_normal_complex
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    T * LinearMap.adjoint T = LinearMap.adjoint T * T ↔
      ∃ A B₀ : V →ₗ[ℂ] V,
        LinearMap.adjoint A = A ∧
        LinearMap.adjoint B₀ = B₀ ∧
        A * B₀ = B₀ * A ∧
        T = A + Complex.I • B₀ := by
  rw [cartesian_decomposition_normal_general T]
  constructor
  · rintro ⟨A, B, hA, hB, hAB, hT⟩
    let B₀ : V →ₗ[ℂ] V := (-Complex.I) • B
    refine ⟨A, B₀, hA, ?_, ?_, ?_⟩
    · -- Milestone 1: Conjugate homogeneity gives `B₀^* = i B^* = -i B = B₀`.
      change LinearMap.adjoint ((-Complex.I) • B) = (-Complex.I) • B
      rw [map_smulₛₗ, hB]
      simp [Complex.conj_I]
    · -- Milestone 2: `A` commutes with `B₀ = -i B`.
      change A * ((-Complex.I) • B) = ((-Complex.I) • B) * A
      rw [mul_smul_comm, smul_mul_assoc, hAB]
    · -- Milestone 3: `i B₀ = i (-i B) = B`, so `T = A + i B₀`.
      change T = A + Complex.I • ((-Complex.I) • B)
      rw [smul_smul]
      simp [hT]
  · rintro ⟨A, B₀, hA, hB₀, hAB₀, hT⟩
    let B : V →ₗ[ℂ] V := Complex.I • B₀
    refine ⟨A, B, hA, ?_, ?_, hT⟩
    · -- Milestone 4: Conjugate homogeneity gives `B^* = -i B₀^* = -i B₀ = -B`.
      change LinearMap.adjoint (Complex.I • B₀) = -(Complex.I • B₀)
      rw [map_smulₛₗ, hB₀]
      simp [Complex.conj_I]
    · -- Milestone 5: `A` commutes with `B = i B₀`.
      change A * (Complex.I • B₀) = (Complex.I • B₀) * A
      rw [mul_smul_comm, smul_mul_assoc, hAB₀]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas
/--
Certifies that `cartesian_decomposition_normal_general` is non-vacuously instantiated
by the non-self-adjoint normal operator `T(x₁, x₂) = (2x₁ - 3x₂, 3x₁ + 2x₂)` on `ℝ²`.
-/
lemma cartesian_decomposition_normal_general_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      T * LinearMap.adjoint T = LinearMap.adjoint T * T := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => e.symm ![2 * x 0 - 3 * x 1, 3 * x 0 + 2 * x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [e] <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [e] <;> ring }
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • 1
  let B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => e.symm ![-3 * x 1, 3 * x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [e] <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [e] <;> ring }
  have hT_ne : T ≠ 0 := by
    intro h0
    have := congr_arg (fun f => f (e.symm ![1, 0]) 0) h0
    simp [T, e] at this
  have hA : LinearMap.adjoint A = A := by
    change LinearMap.adjoint ((2 : ℝ) • (1 : _ →ₗ[ℝ] _)) = (2 : ℝ) • 1
    rw [map_smulₛₗ]
    simp
  have hB : LinearMap.adjoint B = -B := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left]
    simp [B, e, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
    ring
  have hAB : A * B = B * A := by
    ext x i
    simp [A, B, e]
  have hT : T = A + B := by
    ext x i
    fin_cases i <;> simp [T, A, B, e] <;> ring
  refine ⟨T, hT_ne, (cartesian_decomposition_normal_general T).mpr ⟨A, B, hA, hB, hAB, hT⟩⟩

/--
Certifies that `cartesian_decomposition_normal_complex` is non-vacuously instantiated
by a nonzero normal operator on `ℂ²` with nonzero Hermitian and skew-Hermitian parts.
-/
lemma cartesian_decomposition_normal_complex_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧
      T * LinearMap.adjoint T = LinearMap.adjoint T * T := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := (2 + 3 * Complex.I) • 1
  have hT_ne : T ≠ 0 := by
    intro h0
    have hcoeff : (2 + 3 * Complex.I : ℂ) ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      norm_num at this
    have := congr_arg (fun f => f (EuclideanSpace.single 0 1) 0) h0
    simp [T, hcoeff] at this
  have hA : LinearMap.adjoint ((2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 2))) = (2 : ℂ) • 1 := by
    rw [map_smulₛₗ]
    simp [map_ofNat]
  have hB₀ : LinearMap.adjoint ((3 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 2))) = (3 : ℂ) • 1 := by
    rw [map_smulₛₗ]
    simp [map_ofNat]
  have hAB₀ : ((2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) *
      ((3 : ℂ) • 1) =
      ((3 : ℂ) • 1) * ((2 : ℂ) • 1) := by
    ext x i
    simp [mul_left_comm]
  have hT : T = (2 : ℂ) • 1 + Complex.I • ((3 : ℂ) • 1) := by
    ext x i
    simp [T]
    ring
  refine ⟨T, hT_ne, (cartesian_decomposition_normal_complex T).mpr
    ⟨(2 : ℂ) • 1, (3 : ℂ) • 1, hA, hB₀, hAB₀, hT⟩⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.cartesian_decomposition_normal_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cartesian_decomposition_normal_general

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.cartesian_decomposition_normal_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cartesian_decomposition_normal_complex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.cartesian_decomposition_normal_general_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cartesian_decomposition_normal_general_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.cartesian_decomposition_normal_complex_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cartesian_decomposition_normal_complex_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
