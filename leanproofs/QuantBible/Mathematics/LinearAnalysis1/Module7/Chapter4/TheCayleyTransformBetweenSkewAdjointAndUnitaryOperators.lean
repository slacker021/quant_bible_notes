-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization
# Target: Proposition: The Cayley Transform Between Skew-Adjoint and Unitary Operators
# Markdown Proof: [[Proof of The Cayley Transform Between Skew-Adjoint and Unitary Operators]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` models the scalar field
  `𝔽 ∈ {ℝ, ℂ}`, `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, and
  `[FiniteDimensional 𝕜 V]` model the finite-dimensional inner product space `V`
  (which automatically supplies `[CompleteSpace V]`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
For a unitary operator `T` (invertible linear isometry), its adjoint equals
its inverse: `T^* = T⁻¹`.
-/
private lemma adjoint_eq_inv_of_unitary
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (eT : V ≃ₗ[𝕜] V)
    (heT : eT.toLinearMap = T)
    (h_norm : ∀ v : V, ‖T v‖ = ‖v‖) :
    LinearMap.adjoint T = eT.symm.toLinearMap := by
  let f : V ≃ₗᵢ[𝕜] V :=
    { eT with
      norm_map' := fun v => by
        change ‖eT.toLinearMap v‖ = ‖v‖
        rw [heT]
        exact h_norm v }
  have h_adj_mul : LinearMap.adjoint T * T = 1 := by
    apply LinearMap.ext
    intro u
    refine ext_inner_right 𝕜 fun v => ?_
    change ⟪LinearMap.adjoint T (T u), v⟫_𝕜 = ⟪u, v⟫_𝕜
    rw [LinearMap.adjoint_inner_left]
    have h_inner : ⟪f u, f v⟫_𝕜 = ⟪u, v⟫_𝕜 := f.inner_map_map u v
    simpa [f, ← heT] using h_inner
  calc
    LinearMap.adjoint T = LinearMap.adjoint T * 1 := by simp
    _ = LinearMap.adjoint T * (T * eT.symm.toLinearMap) := by
          congr 1
          ext v
          change v = T (eT.symm v)
          rw [← heT]
          exact (eT.apply_symm_apply v).symm
    _ = (LinearMap.adjoint T * T) * eT.symm.toLinearMap := by rw [mul_assoc]
    _ = 1 * eT.symm.toLinearMap := by rw [h_adj_mul]
    _ = eT.symm.toLinearMap := by simp

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Part1

/--
Part 1 of the Cayley transform theorem: if `T` is a unitary operator on a
finite-dimensional inner product space without eigenvalue `1`, then `T - I` is
invertible and `B := (T + I)(T - I)⁻¹` is skew-adjoint (`B^* = -B`).
-/
theorem cayley_unitary_to_skew_adjoint
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (eT : V ≃ₗ[𝕜] V)
    (heT : eT.toLinearMap = T)
    (h_norm : ∀ v : V, ‖T v‖ = ‖v‖)
    (h_no_one : ∀ v : V, T v = v → v = 0) :
    ∃ e : V ≃ₗ[𝕜] V,
      e.toLinearMap = T - 1 ∧
      LinearMap.adjoint ((T + 1) * e.symm.toLinearMap) =
        -((T + 1) * e.symm.toLinearMap) := by
  -- Milestone 1: `T - 1` is injective since `1` is not an eigenvalue, hence bijective.
  have h_inj : Function.Injective (T - (1 : V →ₗ[𝕜] V)) := by
    intro u v huv
    have hsub : (T - (1 : V →ₗ[𝕜] V)) (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    have hTv : T (u - v) = u - v := by
      simpa [sub_eq_zero] using hsub
    exact sub_eq_zero.mp (h_no_one (u - v) hTv)
  have h_bij : Function.Bijective (T - (1 : V →ₗ[𝕜] V)) :=
    ⟨h_inj, (LinearMap.injective_iff_surjective (f := T - 1)).mp h_inj⟩
  let e : V ≃ₗ[𝕜] V := LinearEquiv.ofBijective (T - 1) h_bij
  have he : e.toLinearMap = T - 1 := rfl
  refine ⟨e, he, ?_⟩
  -- Milestone 2: `T^* = T⁻¹`.
  have h_adjT : LinearMap.adjoint T = eT.symm.toLinearMap :=
    adjoint_eq_inv_of_unitary T eT heT h_norm
  -- Milestone 3: `(T - 1)(T + 1) = (T + 1)(T - 1)` and right-inverse identity.
  let B : V →ₗ[𝕜] V := (T + 1) * e.symm.toLinearMap
  have h_comm_base : (T - 1) * (T + 1) = (T + 1) * (T - 1) := by
    ext v
    simp [mul_sub, sub_mul, mul_add, add_mul]
    abel
  have h_right_e : (T - 1) * e.symm.toLinearMap = 1 := by
    ext v
    change (T - 1) (e.symm v) = v
    rw [← he]
    exact e.apply_symm_apply v
  -- Milestone 4: Prove `B^* * (T - 1)^* = (T + 1)^*`.
  have h_B_adj_mul :
      LinearMap.adjoint B * LinearMap.adjoint (T - 1) = LinearMap.adjoint (T + 1) := by
    have h_eq : LinearMap.adjoint (T - 1) = LinearMap.adjoint e.toLinearMap := by rw [he]
    calc
      LinearMap.adjoint B * LinearMap.adjoint (T - 1)
          = (LinearMap.adjoint e.symm.toLinearMap * LinearMap.adjoint (T + 1)) *
              LinearMap.adjoint e.toLinearMap := by
                change LinearMap.adjoint ((T + 1) ∘ₗ e.symm.toLinearMap) *
                  LinearMap.adjoint (T - 1) = _
                rw [LinearMap.adjoint_comp, h_eq]
                rfl
      _ = LinearMap.adjoint (e.toLinearMap * (T + 1) * e.symm.toLinearMap) := by
            rw [mul_assoc]
            change LinearMap.adjoint e.symm.toLinearMap ∘ₗ
              (LinearMap.adjoint (T + 1) ∘ₗ LinearMap.adjoint e.toLinearMap) =
              LinearMap.adjoint ((e.toLinearMap ∘ₗ (T + 1)) ∘ₗ e.symm.toLinearMap)
            rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp]
      _ = LinearMap.adjoint (T + 1) := by
            congr 1
            calc
              e.toLinearMap * (T + 1) * e.symm.toLinearMap
                  = (T - 1) * (T + 1) * e.symm.toLinearMap := by rw [he]
              _ = (T + 1) * (T - 1) * e.symm.toLinearMap := by rw [h_comm_base]
              _ = (T + 1) * ((T - 1) * e.symm.toLinearMap) := by rw [mul_assoc]
              _ = T + 1 := by rw [h_right_e, mul_one]
  -- Evaluate `B^* * (T^* - 1) * T = (T^* + 1) * T`.
  have h_inv_mul : eT.symm.toLinearMap * T = 1 := by
    ext v
    change eT.symm (T v) = v
    rw [← heT]
    exact eT.symm_apply_apply v
  have h_step : LinearMap.adjoint B * (1 - T) = 1 + T := by
    have h_left : LinearMap.adjoint (T - 1) * T = 1 - T := by
      rw [map_sub, LinearMap.adjoint_one, h_adjT, sub_mul, h_inv_mul, one_mul]
    have h_right : LinearMap.adjoint (T + 1) * T = 1 + T := by
      rw [map_add, LinearMap.adjoint_one, h_adjT, add_mul, h_inv_mul, one_mul]
    calc
      LinearMap.adjoint B * (1 - T)
          = LinearMap.adjoint B * (LinearMap.adjoint (T - 1) * T) := by rw [h_left]
      _ = (LinearMap.adjoint B * LinearMap.adjoint (T - 1)) * T := by rw [mul_assoc]
      _ = LinearMap.adjoint (T + 1) * T := by rw [h_B_adj_mul]
      _ = 1 + T := h_right
  -- Conclude `B^* = -B` by multiplying on the right by `e.symm.toLinearMap`.
  calc
    LinearMap.adjoint B
        = LinearMap.adjoint B * ((T - 1) * e.symm.toLinearMap) := by rw [h_right_e, mul_one]
    _ = -(LinearMap.adjoint B * (1 - T)) * e.symm.toLinearMap := by
          rw [← mul_assoc]
          have hneg : T - 1 = -(1 - T) := by abel
          rw [hneg, mul_neg, neg_mul]
    _ = -(1 + T) * e.symm.toLinearMap := by rw [h_step]
    _ = -((T + 1) * e.symm.toLinearMap) := by
          rw [add_comm (1 : V →ₗ[𝕜] V) T, neg_mul]
    _ = -B := rfl

/--
Complex corollary of Part 1: if `T` is a complex unitary operator without
eigenvalue `1`, then `i (T + I)(T - I)⁻¹` is self-adjoint.
-/
theorem cayley_unitary_to_self_adjoint_complex
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (eT : V ≃ₗ[ℂ] V)
    (heT : eT.toLinearMap = T)
    (h_norm : ∀ v : V, ‖T v‖ = ‖v‖)
    (h_no_one : ∀ v : V, T v = v → v = 0) :
    ∃ e : V ≃ₗ[ℂ] V,
      e.toLinearMap = T - 1 ∧
      LinearMap.adjoint (Complex.I • ((T + 1) * e.symm.toLinearMap)) =
        Complex.I • ((T + 1) * e.symm.toLinearMap) := by
  obtain ⟨e, he, h_skew⟩ := cayley_unitary_to_skew_adjoint T eT heT h_norm h_no_one
  refine ⟨e, he, ?_⟩
  rw [map_smulₛₗ, Complex.conj_I, h_skew, neg_smul, smul_neg, neg_neg]

end Part1

section Part2

/--
Part 2 of the Cayley transform theorem: if `T` is a self-adjoint operator on a
finite-dimensional complex inner product space, then `T - iI` is invertible,
`U := (T + iI)(T - iI)⁻¹` is unitary, and `1` is not an eigenvalue of `U`.
-/
theorem cayley_self_adjoint_to_unitary
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_sa : LinearMap.adjoint T = T) :
    ∃ e : V ≃ₗ[ℂ] V,
      e.toLinearMap = T - Complex.I • 1 ∧
      let U := (T + Complex.I • 1) * e.symm.toLinearMap
      (LinearMap.adjoint U * U = 1) ∧
      (U * LinearMap.adjoint U = 1) ∧
      (∀ v : V, ‖U v‖ = ‖v‖) ∧
      (∀ v : V, U v = v → v = 0) := by
  -- Milestone 1: Show `T - iI` and `T + iI` are injective via `‖(T ∓ iI)v‖^2 = ‖Tv‖^2 + ‖v‖^2`.
  have h_sa_inner : ∀ v : V, ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ := by
    intro v
    calc
      ⟪T v, v⟫_ℂ = ⟪LinearMap.adjoint T v, v⟫_ℂ := by rw [h_sa]
      _ = ⟪v, T v⟫_ℂ := LinearMap.adjoint_inner_left T v v
  have h_norm_sub : ∀ v : V, ⟪(T - Complex.I • 1) v, (T - Complex.I • 1) v⟫_ℂ =
      ⟪T v, T v⟫_ℂ + ⟪v, v⟫_ℂ := by
    intro v
    have h_calc : ⟪(T - Complex.I • 1) v, (T - Complex.I • 1) v⟫_ℂ =
        ⟪T v, T v⟫_ℂ - Complex.I * ⟪T v, v⟫_ℂ + Complex.I * ⟪v, T v⟫_ℂ + ⟪v, v⟫_ℂ := by
      change ⟪T v - Complex.I • v, T v - Complex.I • v⟫_ℂ = _
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h_calc, h_sa_inner v]
    ring
  have h_norm_add : ∀ v : V, ⟪(T + Complex.I • 1) v, (T + Complex.I • 1) v⟫_ℂ =
      ⟪T v, T v⟫_ℂ + ⟪v, v⟫_ℂ := by
    intro v
    have h_calc : ⟪(T + Complex.I • 1) v, (T + Complex.I • 1) v⟫_ℂ =
        ⟪T v, T v⟫_ℂ + Complex.I * ⟪T v, v⟫_ℂ - Complex.I * ⟪v, T v⟫_ℂ + ⟪v, v⟫_ℂ := by
      change ⟪T v + Complex.I • v, T v + Complex.I • v⟫_ℂ = _
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h_calc, h_sa_inner v]
    ring
  have h_inj_sub : Function.Injective (T - Complex.I • (1 : V →ₗ[ℂ] V)) := by
    intro u v huv
    have h0 : (T - Complex.I • (1 : V →ₗ[ℂ] V)) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hsum : ⟪T (u - v), T (u - v)⟫_ℂ + ⟪u - v, u - v⟫_ℂ = 0 := by
      rw [← h_norm_sub (u - v), h0, inner_zero_left]
    have hre : ‖T (u - v)‖ ^ 2 + ‖u - v‖ ^ 2 = 0 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hsum
      have := congrArg Complex.re hsum
      norm_cast at this
    have hsq : ‖u - v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T (u - v)‖, sq_nonneg ‖u - v‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have h_inj_add : Function.Injective (T + Complex.I • (1 : V →ₗ[ℂ] V)) := by
    intro u v huv
    have h0 : (T + Complex.I • (1 : V →ₗ[ℂ] V)) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hsum : ⟪T (u - v), T (u - v)⟫_ℂ + ⟪u - v, u - v⟫_ℂ = 0 := by
      rw [← h_norm_add (u - v), h0, inner_zero_left]
    have hre : ‖T (u - v)‖ ^ 2 + ‖u - v‖ ^ 2 = 0 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hsum
      have := congrArg Complex.re hsum
      norm_cast at this
    have hsq : ‖u - v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T (u - v)‖, sq_nonneg ‖u - v‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective (T - Complex.I • 1)
    ⟨h_inj_sub, (LinearMap.injective_iff_surjective (f := T - Complex.I • 1)).mp h_inj_sub⟩
  have he : e.toLinearMap = T - Complex.I • 1 := rfl
  let U : V →ₗ[ℂ] V := (T + Complex.I • 1) * e.symm.toLinearMap
  -- Milestone 2: `U` is an isometry directly from `‖(T + iI)w‖^2 = ‖(T - iI)w‖^2`.
  have h_norm : ∀ v : V, ‖U v‖ = ‖v‖ := by
    intro v
    set w := e.symm v
    have hw : (T - Complex.I • 1) w = v := by
      rw [← he]
      exact e.apply_symm_apply v
    have hUv : U v = (T + Complex.I • 1) w := rfl
    have h_inner_eq : ⟪U v, U v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [hUv, ← hw, h_norm_add w, h_norm_sub w]
    have h_sq_eq : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h_inner_eq
      have := congrArg Complex.re h_inner_eq
      norm_cast at this
    nlinarith [norm_nonneg (U v), norm_nonneg v]
  -- Milestone 3: Deduce `U^* U = 1` and `U U^* = 1`.
  let e₂ : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective (T + Complex.I • 1)
    ⟨h_inj_add, (LinearMap.injective_iff_surjective (f := T + Complex.I • 1)).mp h_inj_add⟩
  let eU : V ≃ₗ[ℂ] V := e.symm.trans e₂
  have heU : eU.toLinearMap = U := rfl
  have h_adjU : LinearMap.adjoint U = eU.symm.toLinearMap :=
    adjoint_eq_inv_of_unitary U eU heU h_norm
  have h_left_inv : LinearMap.adjoint U * U = 1 := by
    rw [h_adjU]
    ext v
    exact eU.symm_apply_apply v
  have h_right_inv : U * LinearMap.adjoint U = 1 := by
    rw [h_adjU]
    ext v
    exact eU.apply_symm_apply v
  -- Milestone 4: `1` is not an eigenvalue of `U`.
  have h_no_one : ∀ v : V, U v = v → v = 0 := by
    intro v hv
    set w := e.symm v
    have hw : (T - Complex.I • 1) w = v := by
      rw [← he]
      exact e.apply_symm_apply v
    have hUv : (T + Complex.I • 1) w = (T - Complex.I • 1) w := by
      rw [hw]
      exact hv
    have h_two_i : (2 * Complex.I) • w = 0 := by
      have hsub : ((T + Complex.I • 1) w) - ((T - Complex.I • 1) w) = 0 := sub_eq_zero.mpr hUv
      have : (2 * Complex.I) • w = ((T + Complex.I • 1) w) - ((T - Complex.I • 1) w) := by
        simp [two_mul, add_smul]
      rw [this, hsub]
    have hw0 : w = 0 := (smul_eq_zero.mp h_two_i).resolve_left (by norm_num [Complex.I_ne_zero])
    rw [← hw, hw0, map_zero]
  exact ⟨e, he, h_left_inv, h_right_inv, h_norm, h_no_one⟩

end Part2

section Part3

/--
Part 3 of the Cayley transform theorem: if `B` is a skew-adjoint operator on a
finite-dimensional inner product space over `ℝ` or `ℂ`, then `I + B` is
invertible, `W := (I - B)(I + B)⁻¹` is unitary, and `-1` is not an eigenvalue of `W`.
-/
theorem cayley_skew_adjoint_to_unitary
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (B : V →ₗ[𝕜] V)
    (h_skew : LinearMap.adjoint B = -B) :
    ∃ e : V ≃ₗ[𝕜] V,
      e.toLinearMap = 1 + B ∧
      let W := (1 - B) * e.symm.toLinearMap
      (LinearMap.adjoint W * W = 1) ∧
      (W * LinearMap.adjoint W = 1) ∧
      (∀ v : V, ‖W v‖ = ‖v‖) ∧
      (∀ v : V, W v = -v → v = 0) := by
  -- Milestone 1: `‖(1 ± B)v‖^2 = ‖v‖^2 + ‖Bv‖^2` implies injectivity of `1 + B` and `1 - B`.
  have h_skew_inner : ∀ v : V, ⟪v, B v⟫_𝕜 = -⟪B v, v⟫_𝕜 := by
    intro v
    calc
      ⟪v, B v⟫_𝕜 = ⟪LinearMap.adjoint B v, v⟫_𝕜 := (LinearMap.adjoint_inner_left B v v).symm
      _ = ⟪-B v, v⟫_𝕜 := by rw [h_skew]; rfl
      _ = -⟪B v, v⟫_𝕜 := inner_neg_left (B v) v
  have h_norm_add : ∀ v : V, ⟪(1 + B) v, (1 + B) v⟫_𝕜 = ⟪v, v⟫_𝕜 + ⟪B v, B v⟫_𝕜 := by
    intro v
    change ⟪v + B v, v + B v⟫_𝕜 = ⟪v, v⟫_𝕜 + ⟪B v, B v⟫_𝕜
    rw [inner_add_left, inner_add_right, inner_add_right, h_skew_inner v]
    ring
  have h_norm_sub : ∀ v : V, ⟪(1 - B) v, (1 - B) v⟫_𝕜 = ⟪v, v⟫_𝕜 + ⟪B v, B v⟫_𝕜 := by
    intro v
    change ⟪v - B v, v - B v⟫_𝕜 = ⟪v, v⟫_𝕜 + ⟪B v, B v⟫_𝕜
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h_skew_inner v]
    ring
  have h_inj_add : Function.Injective ((1 : V →ₗ[𝕜] V) + B) := by
    intro u v huv
    have h0 : ((1 : V →ₗ[𝕜] V) + B) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hsum : ⟪u - v, u - v⟫_𝕜 + ⟪B (u - v), B (u - v)⟫_𝕜 = 0 := by
      rw [← h_norm_add (u - v), h0, inner_zero_left]
    have hre : ‖u - v‖ ^ 2 + ‖B (u - v)‖ ^ 2 = 0 := by
      have := congrArg RCLike.re hsum
      simpa [inner_self_eq_norm_sq] using this
    have hsq : ‖u - v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u - v‖, sq_nonneg ‖B (u - v)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have h_inj_sub : Function.Injective ((1 : V →ₗ[𝕜] V) - B) := by
    intro u v huv
    have h0 : ((1 : V →ₗ[𝕜] V) - B) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hsum : ⟪u - v, u - v⟫_𝕜 + ⟪B (u - v), B (u - v)⟫_𝕜 = 0 := by
      rw [← h_norm_sub (u - v), h0, inner_zero_left]
    have hre : ‖u - v‖ ^ 2 + ‖B (u - v)‖ ^ 2 = 0 := by
      have := congrArg RCLike.re hsum
      simpa [inner_self_eq_norm_sq] using this
    have hsq : ‖u - v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u - v‖, sq_nonneg ‖B (u - v)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let e : V ≃ₗ[𝕜] V := LinearEquiv.ofBijective (1 + B)
    ⟨h_inj_add, (LinearMap.injective_iff_surjective (f := 1 + B)).mp h_inj_add⟩
  have he : e.toLinearMap = 1 + B := rfl
  let W : V →ₗ[𝕜] V := (1 - B) * e.symm.toLinearMap
  -- Milestone 2: `W` is an isometry.
  have h_norm : ∀ v : V, ‖W v‖ = ‖v‖ := by
    intro v
    set w := e.symm v
    have hw : (1 + B) w = v := by
      rw [← he]
      exact e.apply_symm_apply v
    have hWv : W v = (1 - B) w := rfl
    have h_inner_eq : ⟪W v, W v⟫_𝕜 = ⟪v, v⟫_𝕜 := by
      rw [hWv, ← hw, h_norm_sub w, h_norm_add w]
    have h_sq_eq : ‖W v‖ ^ 2 = ‖v‖ ^ 2 := by
      have := congrArg RCLike.re h_inner_eq
      simpa [inner_self_eq_norm_sq] using this
    nlinarith [norm_nonneg (W v), norm_nonneg v]
  -- Milestone 3: `W^* W = 1` and `W W^* = 1`.
  let e₂ : V ≃ₗ[𝕜] V := LinearEquiv.ofBijective (1 - B)
    ⟨h_inj_sub, (LinearMap.injective_iff_surjective (f := 1 - B)).mp h_inj_sub⟩
  let eW : V ≃ₗ[𝕜] V := e.symm.trans e₂
  have heW : eW.toLinearMap = W := rfl
  have h_adjW : LinearMap.adjoint W = eW.symm.toLinearMap :=
    adjoint_eq_inv_of_unitary W eW heW h_norm
  have h_left_inv : LinearMap.adjoint W * W = 1 := by
    rw [h_adjW]
    ext v
    exact eW.symm_apply_apply v
  have h_right_inv : W * LinearMap.adjoint W = 1 := by
    rw [h_adjW]
    ext v
    exact eW.apply_symm_apply v
  -- Milestone 4: `-1` is not an eigenvalue of `W`.
  have h_no_neg_one : ∀ v : V, W v = -v → v = 0 := by
    intro v hv
    set w := e.symm v
    have hw : (1 + B) w = v := by
      rw [← he]
      exact e.apply_symm_apply v
    have hWv : (1 - B) w = -((1 + B) w) := by
      rw [hw]
      exact hv
    have h_two : (2 : 𝕜) • w = 0 := by
      have hadd : ((1 - B) w) + ((1 + B) w) = 0 := by rw [hWv, neg_add_cancel]
      have : (2 : 𝕜) • w = ((1 - B) w) + ((1 + B) w) := by
        simp [two_smul]
      rw [this, hadd]
    have hw0 : w = 0 := (smul_eq_zero.mp h_two).resolve_left (by norm_num)
    rw [← hw, hw0, map_zero]
  exact ⟨e, he, h_left_inv, h_right_inv, h_norm, h_no_neg_one⟩

end Part3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `cayley_self_adjoint_to_unitary` are jointly
satisfiable by a non-zero self-adjoint operator on `ℂ²`.
-/
lemma cayley_self_adjoint_to_unitary_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      LinearMap.adjoint T = T ∧ T ≠ 0 := by
  refine ⟨LinearMap.id, by simp, ?_⟩
  intro h
  have := congrArg (fun S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) =>
    S (EuclideanSpace.single 0 (1 : ℂ))) h
  simp at this

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.cayley_unitary_to_skew_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_unitary_to_skew_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.cayley_unitary_to_self_adjoint_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_unitary_to_self_adjoint_complex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.cayley_self_adjoint_to_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_self_adjoint_to_unitary

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.cayley_skew_adjoint_to_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_skew_adjoint_to_unitary

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.cayley_self_adjoint_to_unitary_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_self_adjoint_to_unitary_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
