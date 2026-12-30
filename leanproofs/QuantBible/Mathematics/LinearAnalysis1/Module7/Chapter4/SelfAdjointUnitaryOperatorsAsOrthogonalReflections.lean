-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization
# Target: Theorem: Self-Adjoint Unitary Operators as Orthogonal Reflections
# Markdown Proof: [[Proof of Self-Adjoint Unitary Operators as Orthogonal Reflections]]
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

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Characterizes self-adjoint unitary operators on a finite-dimensional inner
product space over `ℝ` or `ℂ` as orthogonal reflections across a subspace.

The following three conditions are equivalent for a linear operator
`S : V →ₗ[𝕜] V`:
1. `S` is self-adjoint and unitary (`adjoint S = S` and `adjoint S * S = id`).
2. There exists a self-adjoint idempotent operator (orthogonal projection)
   `P : V →ₗ[𝕜] V` such that `S = 2 • P - id`.
3. There exists a subspace `U : Submodule 𝕜 V` such that `S u = u` for all
   `u ∈ U` and `S w = -w` for all `w ∈ Uᗮ`.
-/
theorem self_adjoint_unitary_tfae
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (S : V →ₗ[𝕜] V) :
    List.TFAE
      [ LinearMap.adjoint S = S ∧ LinearMap.adjoint S * S = LinearMap.id
      , ∃ P : V →ₗ[𝕜] V,
          LinearMap.adjoint P = P ∧
          P * P = P ∧
          S = (2 : 𝕜) • P - LinearMap.id
      , ∃ U : Submodule 𝕜 V,
          (∀ u ∈ U, S u = u) ∧
          (∀ w ∈ Uᗮ, S w = -w)
      ] := by
  tfae_have 1 → 2 := by
    rintro ⟨h_sa, h_unit⟩
    -- Milestone 1: Deduce `S^2 = id` from `S^* = S` and `S^* S = id`.
    have h_sq : S * S = LinearMap.id := by
      simpa [h_sa] using h_unit
    -- Milestone 2: Define the orthogonal projection candidate `P = (1/2)(id + S)`.
    have h_two_ne : (2 : 𝕜) ≠ 0 := by norm_num
    let P : V →ₗ[𝕜] V := (2 : 𝕜)⁻¹ • (LinearMap.id + S)
    refine ⟨P, ?_, ?_, ?_⟩
    · -- Verify self-adjointness: `P^* = P`.
      apply LinearMap.ext
      intro u
      refine ext_inner_right 𝕜 fun v => ?_
      rw [LinearMap.adjoint_inner_left]
      have h_star_two_inv : starRingEnd 𝕜 ((2 : 𝕜)⁻¹) = (2 : 𝕜)⁻¹ := by
        simp [map_ofNat]
      have h_s_sa : ⟪u, S v⟫_𝕜 = ⟪S u, v⟫_𝕜 := by
        calc
          ⟪u, S v⟫_𝕜 = ⟪LinearMap.adjoint S u, v⟫_𝕜 := by rw [LinearMap.adjoint_inner_left]
          _ = ⟪S u, v⟫_𝕜 := by rw [h_sa]
      simp [P, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        h_star_two_inv, h_s_sa]
    · -- Verify idempotence: `P^2 = P`.
      ext v
      have h_sv : S (S v) = v := by
        have := congrArg (fun T : V →ₗ[𝕜] V => T v) h_sq
        simpa [mul_apply_eq_comp] using this
      calc
        (P * P) v
            = (2 : 𝕜)⁻¹ • ((2 : 𝕜)⁻¹ • (v + S v) + S ((2 : 𝕜)⁻¹ • (v + S v))) := by
                simp [P]
        _ = (2 : 𝕜)⁻¹ • ((2 : 𝕜)⁻¹ • (v + S v) + (2 : 𝕜)⁻¹ • (S v + S (S v))) := by
              simp [map_smul, map_add]
        _ = (2 : 𝕜)⁻¹ • ((2 : 𝕜)⁻¹ • (v + S v) + (2 : 𝕜)⁻¹ • (S v + v)) := by
              rw [h_sv]
        _ = (2 : 𝕜)⁻¹ • ((2 : 𝕜)⁻¹ • ((2 : 𝕜) • (v + S v))) := by
              congr 1
              rw [← smul_add, add_comm (S v) v, ← two_smul 𝕜 (v + S v)]
        _ = (2 : 𝕜)⁻¹ • (v + S v) := by
              rw [smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h_two_ne, mul_one]
        _ = P v := rfl
    · -- Verify `S = 2 • P - id`.
      ext v
      calc
        S v = (v + S v) - v := by abel
        _ = ((2 : 𝕜) * (2 : 𝕜)⁻¹) • (v + S v) - v := by
              rw [mul_inv_cancel₀ h_two_ne, one_smul]
        _ = (2 : 𝕜) • P v - v := by
              simp [P, smul_smul]
        _ = ((2 : 𝕜) • P - (LinearMap.id : V →ₗ[𝕜] V)) v := by
              simp
  tfae_have 2 → 3 := by
    rintro ⟨P, hP_sa, hP_idem, hS_eq⟩
    refine ⟨LinearMap.range P, ?_, ?_⟩
    · -- Milestone 3: For `u = P x ∈ range P`, `P u = u`, hence `S u = u`.
      rintro u ⟨x, rfl⟩
      have hPu : P (P x) = P x := by
        have := congrArg (fun T : V →ₗ[𝕜] V => T x) hP_idem
        simpa [mul_apply_eq_comp] using this
      calc
        S (P x) = ((2 : 𝕜) • P - (LinearMap.id : V →ₗ[𝕜] V)) (P x) := by rw [hS_eq]
        _ = (2 : 𝕜) • P (P x) - P x := by simp
        _ = (2 : 𝕜) • P x - P x := by rw [hPu]
        _ = P x := by rw [two_smul, add_sub_cancel_right]
    · -- Milestone 4: For `w ∈ (range P)ᗮ`, `P w = 0`, hence `S w = -w`.
      intro w hw
      have hPw : P w = 0 := by
        have h_mem : P (P w) ∈ LinearMap.range P := ⟨P w, rfl⟩
        have h_inner_zero : ⟪P w, P w⟫_𝕜 = 0 := by
          calc
            ⟪P w, P w⟫_𝕜 = ⟪w, LinearMap.adjoint P (P w)⟫_𝕜 := by
              rw [LinearMap.adjoint_inner_right]
            _ = ⟪w, P (P w)⟫_𝕜 := by rw [hP_sa]
            _ = 0 := Submodule.inner_left_of_mem_orthogonal h_mem hw
        exact inner_self_eq_zero.mp h_inner_zero
      calc
        S w = ((2 : 𝕜) • P - (LinearMap.id : V →ₗ[𝕜] V)) w := by rw [hS_eq]
        _ = (2 : 𝕜) • P w - w := by simp
        _ = (2 : 𝕜) • (0 : V) - w := by rw [hPw]
        _ = -w := by simp
  tfae_have 3 → 1 := by
    rintro ⟨U, hU, hU_orth⟩
    -- Milestone 5: Show `S` is self-adjoint using `V = U ⊕ Uᗮ`.
    have h_sa : LinearMap.adjoint S = S := by
      apply LinearMap.ext
      intro v₁
      refine ext_inner_right 𝕜 fun v₂ => ?_
      rw [LinearMap.adjoint_inner_left]
      have h_sup : U ⊔ Uᗮ = ⊤ := U.sup_orthogonal_of_hasOrthogonalProjection
      obtain ⟨u₁, hu₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp (h_sup ▸ Submodule.mem_top : v₁ ∈ U ⊔ Uᗮ)
      obtain ⟨u₂, hu₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp (h_sup ▸ Submodule.mem_top : v₂ ∈ U ⊔ Uᗮ)
      have h_su₁ : S u₁ = u₁ := hU u₁ hu₁
      have h_sw₁ : S w₁ = -w₁ := hU_orth w₁ hw₁
      have h_su₂ : S u₂ = u₂ := hU u₂ hu₂
      have h_sw₂ : S w₂ = -w₂ := hU_orth w₂ hw₂
      have h_uw₁₂ : ⟪u₁, w₂⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal hu₁ hw₂
      have h_uw₂₁ : ⟪u₂, w₁⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal hu₂ hw₁
      have h_wu₁₂ : ⟪w₁, u₂⟫_𝕜 = 0 := by
        rw [← inner_conj_symm, h_uw₂₁, map_zero]
      calc
        ⟪u₁ + w₁, S (u₂ + w₂)⟫_𝕜
            = ⟪u₁ + w₁, u₂ - w₂⟫_𝕜 := by
                rw [map_add, h_su₂, h_sw₂, sub_eq_add_neg]
        _ = ⟪u₁, u₂⟫_𝕜 - ⟪u₁, w₂⟫_𝕜 + ⟪w₁, u₂⟫_𝕜 - ⟪w₁, w₂⟫_𝕜 := by
              rw [inner_add_left, inner_sub_right, inner_sub_right]
              ring
        _ = ⟪u₁, u₂⟫_𝕜 - ⟪w₁, w₂⟫_𝕜 := by
              rw [h_uw₁₂, h_wu₁₂]
              ring
        _ = ⟪u₁, u₂⟫_𝕜 + ⟪u₁, w₂⟫_𝕜 - ⟪w₁, u₂⟫_𝕜 - ⟪w₁, w₂⟫_𝕜 := by
              rw [h_uw₁₂, h_wu₁₂]
              ring
        _ = ⟪u₁ - w₁, u₂ + w₂⟫_𝕜 := by
              rw [inner_sub_left, inner_add_right, inner_add_right]
              ring
        _ = ⟪S (u₁ + w₁), u₂ + w₂⟫_𝕜 := by
              rw [map_add, h_su₁, h_sw₁, sub_eq_add_neg]
    -- Milestone 6: Show `S^* * S = id` using `S^* = S` and `S^2 = id` on `U ⊕ Uᗮ`.
    have h_unit : LinearMap.adjoint S * S = LinearMap.id := by
      rw [h_sa]
      apply LinearMap.ext
      intro v
      have h_sup : U ⊔ Uᗮ = ⊤ := U.sup_orthogonal_of_hasOrthogonalProjection
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (h_sup ▸ Submodule.mem_top : v ∈ U ⊔ Uᗮ)
      calc
        (S * S) (u + w) = S (S u + S w) := by
          simp [map_add]
        _ = S (u + (-w)) := by
              rw [hU u hu, hU_orth w hw]
        _ = S u + S (-w) := by
              rw [map_add]
        _ = u + (-(-w)) := by
              rw [hU u hu, map_neg, hU_orth w hw]
        _ = u + w := by simp
        _ = LinearMap.id (u + w) := rfl
    exact ⟨h_sa, h_unit⟩
  tfae_finish

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the reflection `S(x₀, x₁) = (x₀, -x₁)` on `ℝ²` satisfies the
self-adjoint unitary condition while being distinct from the identity operator.
-/
lemma self_adjoint_unitary_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (LinearMap.adjoint S = S ∧ LinearMap.adjoint S * S = LinearMap.id) ∧
      S ≠ LinearMap.id := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then v 0 else -v 1)
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }
  have h_sa : LinearMap.adjoint S = S := by
    apply LinearMap.ext
    intro u
    refine ext_inner_right ℝ fun v => ?_
    rw [LinearMap.adjoint_inner_left]
    simp [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have h_unit : LinearMap.adjoint S * S = LinearMap.id := by
    rw [h_sa]
    apply LinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp [S]
  have h_ne_id : S ≠ LinearMap.id := by
    intro h_eq
    let e₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0)
    have := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) =>
      T e₁ 1) h_eq
    simp [S, e₁] at this
    norm_num at this
  exact ⟨S, ⟨h_sa, h_unit⟩, h_ne_id⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.self_adjoint_unitary_tfae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_unitary_tfae

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.self_adjoint_unitary_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_unitary_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
