-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Proposition: Algebraic Closure, Commutativity of Products, and Inversion of Self-Adjoint Operators
# Markdown Proof: [[Proof of Algebraic Closure, Commutativity of Products, and Inversion of Self-Adjoint Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 for
  commutativity of products, inversion of self-adjoint operators, the real subspace of
  self-adjoint operators, and failure of closure under complex scalar multiplication.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open scoped InnerProductSpace

-- Zone 5: Primary Target Theorems

section CommutativityOfProducts

/--
Establishes that the product of two self-adjoint linear operators on a finite-dimensional
inner product space over `ℝ` or `ℂ` is self-adjoint if and only if the operators commute.
-/
theorem self_adjoint_mul_iff_commute
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (S T : V →ₗ[𝕜] V)
    (h_sa_S : LinearMap.adjoint S = S)
    (h_sa_T : LinearMap.adjoint T = T) :
    LinearMap.adjoint (S * T) = S * T ↔ T * S = S * T := by
  -- Milestone 1: Apply the product rule for adjoints: `(S * T)* = T* * S* = T * S`.
  have h_adj_mul : LinearMap.adjoint (S * T) = T * S := by
    calc
      LinearMap.adjoint (S * T) = LinearMap.adjoint T * LinearMap.adjoint S := by
        exact LinearMap.adjoint_comp S T
      _ = T * S := by
        rw [h_sa_T, h_sa_S]
  -- Milestone 2: Substitute `(S * T)* = T * S` into the self-adjointness condition.
  rw [h_adj_mul]

end CommutativityOfProducts

section InversionOfSelfAdjoint

/--
Establishes that for an invertible linear operator `T` on a finite-dimensional inner product
space over `ℝ` or `ℂ`, `T` is self-adjoint if and only if `T⁻¹` is self-adjoint.
-/
theorem self_adjoint_inv_iff
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V ≃ₗ[𝕜] V) :
    LinearMap.adjoint T.toLinearMap = T.toLinearMap ↔
      LinearMap.adjoint T.symm.toLinearMap = T.symm.toLinearMap := by
  constructor
  · -- Forward implication: `T* = T` implies `(T⁻¹)* = T⁻¹`.
    intro h_sa
    have h_right : T.toLinearMap * LinearMap.adjoint T.symm.toLinearMap = LinearMap.id := by
      calc
        T.toLinearMap * LinearMap.adjoint T.symm.toLinearMap
            = LinearMap.adjoint T.toLinearMap * LinearMap.adjoint T.symm.toLinearMap := by
                rw [h_sa]
        _ = LinearMap.adjoint (T.symm.toLinearMap * T.toLinearMap) := by
              exact (LinearMap.adjoint_comp T.symm.toLinearMap T.toLinearMap).symm
        _ = LinearMap.adjoint (LinearMap.id : V →ₗ[𝕜] V) := by
              have h_id : T.symm.toLinearMap * T.toLinearMap = LinearMap.id := by
                ext v
                simp
              rw [h_id]
        _ = LinearMap.id := LinearMap.adjoint_id
    calc
      LinearMap.adjoint T.symm.toLinearMap
          = LinearMap.id * LinearMap.adjoint T.symm.toLinearMap := by
              ext v; simp
      _ = (T.symm.toLinearMap * T.toLinearMap) * LinearMap.adjoint T.symm.toLinearMap := by
            have h_id : T.symm.toLinearMap * T.toLinearMap = LinearMap.id := by
              ext v
              simp
            rw [h_id]
      _ = T.symm.toLinearMap * (T.toLinearMap * LinearMap.adjoint T.symm.toLinearMap) := by
            exact mul_assoc _ _ _
      _ = T.symm.toLinearMap * LinearMap.id := by
            rw [h_right]
      _ = T.symm.toLinearMap := by
            ext v; simp
  · -- Converse implication: `(T⁻¹)* = T⁻¹` implies `T* = T`.
    intro h_sa_inv
    have h_left : LinearMap.adjoint T.toLinearMap * T.symm.toLinearMap = LinearMap.id := by
      calc
        LinearMap.adjoint T.toLinearMap * T.symm.toLinearMap
            = LinearMap.adjoint T.toLinearMap * LinearMap.adjoint T.symm.toLinearMap := by
                rw [h_sa_inv]
        _ = LinearMap.adjoint (T.symm.toLinearMap * T.toLinearMap) := by
              exact (LinearMap.adjoint_comp T.symm.toLinearMap T.toLinearMap).symm
        _ = LinearMap.adjoint (LinearMap.id : V →ₗ[𝕜] V) := by
              have h_id : T.symm.toLinearMap * T.toLinearMap = LinearMap.id := by
                ext v
                simp
              rw [h_id]
        _ = LinearMap.id := LinearMap.adjoint_id
    calc
      LinearMap.adjoint T.toLinearMap
          = LinearMap.adjoint T.toLinearMap * LinearMap.id := by
              ext v; simp
      _ = LinearMap.adjoint T.toLinearMap * (T.symm.toLinearMap * T.toLinearMap) := by
            have h_id : T.symm.toLinearMap * T.toLinearMap = LinearMap.id := by
              ext v
              simp
            rw [h_id]
      _ = (LinearMap.adjoint T.toLinearMap * T.symm.toLinearMap) * T.toLinearMap := by
            exact (mul_assoc _ _ _).symm
      _ = LinearMap.id * T.toLinearMap := by
            rw [h_left]
      _ = T.toLinearMap := by
            ext v; simp

end InversionOfSelfAdjoint

section RealSubspaceClosure

/--
Constructs the real subspace of self-adjoint linear operators on a finite-dimensional real
inner product space.
-/
def realSelfAdjointSubspace
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {T : V →ₗ[ℝ] V | LinearMap.adjoint T = T}
  zero_mem' := by
    exact map_zero LinearMap.adjoint
  add_mem' := by
    intro S T hS hT
    change LinearMap.adjoint (S + T) = S + T
    rw [map_add, hS, hT]
  smul_mem' := by
    intro c T hT
    change LinearMap.adjoint (c • T) = c • T
    rw [LinearMap.adjoint.map_smulₛₗ, RCLike.conj_to_real, hT]

end RealSubspaceClosure

section FailureOverComplex

/--
Establishes that on a nonzero finite-dimensional complex inner product space, the set of
self-adjoint operators is not closed under complex scalar multiplication because `i • id`
is not self-adjoint.
-/
theorem complex_self_adjoint_not_closed_under_smul
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] :
    LinearMap.adjoint (Complex.I • (LinearMap.id : V →ₗ[ℂ] V)) ≠
      Complex.I • (LinearMap.id : V →ₗ[ℂ] V) := by
  intro h_eq
  -- Milestone 1: Compute `(i • id)* = -i • id` via conjugate homogeneity.
  have h_adj :
      LinearMap.adjoint (Complex.I • (LinearMap.id : V →ₗ[ℂ] V)) =
        (-Complex.I) • (LinearMap.id : V →ₗ[ℂ] V) := by
    rw [LinearMap.adjoint.map_smulₛₗ, LinearMap.adjoint_id, Complex.conj_I]
  -- Milestone 2: Evaluate at a nonzero vector `v ∈ V` to reach a contradiction.
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h_eval : ((-Complex.I) • (LinearMap.id : V →ₗ[ℂ] V)) v =
      (Complex.I • (LinearMap.id : V →ₗ[ℂ] V)) v := by
    rw [← h_adj, h_eq]
  have h_sub : (2 * Complex.I) • v = 0 := by
    have h_v : Complex.I • v + Complex.I • v = 0 := by
      have := sub_eq_zero.mpr h_eval.symm
      simpa [LinearMap.smul_apply, sub_eq_add_neg] using this
    simpa [two_mul, add_smul] using h_v
  have h_two_I_ne : (2 * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact hv ((smul_eq_zero.mp h_sub).resolve_left h_two_I_ne)

end FailureOverComplex

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `self_adjoint_mul_iff_commute` and `self_adjoint_inv_iff`
are jointly satisfiable on `ℝ²` by the diagonal operators `S(x₁, x₂) = (2x₁, 3x₂)` and
`T(x₁, x₂) = (5x₁, -x₂)`.
-/
lemma self_adjoint_algebraic_closure_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearMap.adjoint S = S ∧
      LinearMap.adjoint T.toLinearMap = T.toLinearMap ∧
      T.toLinearMap * S = S * T.toLinearMap ∧
      LinearMap.adjoint (S * T.toLinearMap) = S * T.toLinearMap ∧
      LinearMap.adjoint T.symm.toLinearMap = T.symm.toLinearMap := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![2 * x 0, 3 * x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![5 * x 0, -x 1]
      invFun := fun x => WithLp.toLp 2 ![(1 / 5 : ℝ) * x 0, -x 1]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp <;> ring
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp <;> ring
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }
  have hS : LinearMap.adjoint S = S := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    simp [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hT : LinearMap.adjoint T.toLinearMap = T.toLinearMap := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have h_comm : T.toLinearMap * S = S * T.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext i
    fin_cases i <;> simp [S, T] <;> ring
  have h_mul : LinearMap.adjoint (S * T.toLinearMap) = S * T.toLinearMap :=
    (self_adjoint_mul_iff_commute S T.toLinearMap hS hT).mpr h_comm
  have h_inv : LinearMap.adjoint T.symm.toLinearMap = T.symm.toLinearMap :=
    (self_adjoint_inv_iff T).mp hT
  exact ⟨S, T, hS, hT, h_comm, h_mul, h_inv⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.self_adjoint_mul_iff_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_mul_iff_commute

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.self_adjoint_inv_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_inv_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.realSelfAdjointSubspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realSelfAdjointSubspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.complex_self_adjoint_not_closed_under_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_self_adjoint_not_closed_under_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.self_adjoint_algebraic_closure_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_algebraic_closure_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
