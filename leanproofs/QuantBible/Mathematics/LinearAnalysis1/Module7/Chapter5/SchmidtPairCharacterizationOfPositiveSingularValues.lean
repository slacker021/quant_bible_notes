-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 5 (Singular Value Decomposition)
# Target: Proposition: Schmidt-Pair Characterization of Positive Singular Values
# Markdown Proof: [[Proof of Schmidt-Pair Characterization of Positive Singular Values]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜` uses `RCLike 𝕜` to cover both `ℝ` and `ℂ` uniformly.
  A positive real number `s > 0` is a singular value of `T` iff `s^2` is an eigenvalue
  of `T^* ∘ₗ T`.
  Additional Lean-only technical typeclasses: `CompleteSpace` is derived from `FiniteDimensional`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

open LinearMap

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for finite-dimensional inner product spaces `V` and `W` over `𝕜` (`ℝ` or `ℂ`),
a linear map `T : V →ₗ[𝕜] W`, and a strictly positive real scalar `s > 0`, the quantity `s^2`
is an eigenvalue of `T^* T` if and only if there exist nonzero vectors `v ∈ V` and `w ∈ W`
such that `T v = s w` and `T^* w = s v`.
-/
theorem schmidt_pair_characterization_of_positive_singular_values
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (s : ℝ)
    (h_s_pos : 0 < s) :
    (∃ v : V, v ≠ 0 ∧ (LinearMap.adjoint T ∘ₗ T) v = ((s ^ 2 : ℝ) : 𝕜) • v) ↔
    (∃ (v : V) (w : W),
      v ≠ 0 ∧
      w ≠ 0 ∧
      T v = ((s : ℝ) : 𝕜) • w ∧
      LinearMap.adjoint T w = ((s : ℝ) : 𝕜) • v) := by
  have h_s_ne_zero : s ≠ 0 := ne_of_gt h_s_pos
  have h_sk_ne_zero : ((s : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast h_s_ne_zero
  constructor
  · -- Forward direction: singular value implies existence of a Schmidt pair.
    rintro ⟨v, h_v_ne, h_eig⟩
    -- Milestone 1: Define w := s⁻¹ • T v, which immediately satisfies T v = s • w.
    let w : W := (((s⁻¹ : ℝ) : 𝕜)) • T v
    have h_Tv : T v = ((s : ℝ) : 𝕜) • w := by
      dsimp [w]
      rw [smul_smul]
      have h_mul : ((s : ℝ) : 𝕜) * ((s⁻¹ : ℝ) : 𝕜) = 1 := by
        exact_mod_cast mul_inv_cancel₀ h_s_ne_zero
      rw [h_mul, one_smul]
    -- Milestone 2: Apply T* to w and substitute (T* T) v = s^2 v to obtain T* w = s v.
    have h_Tadj_w : LinearMap.adjoint T w = ((s : ℝ) : 𝕜) • v := by
      calc
        LinearMap.adjoint T w
            = LinearMap.adjoint T (((s⁻¹ : ℝ) : 𝕜) • T v) := rfl
        _ = ((s⁻¹ : ℝ) : 𝕜) • LinearMap.adjoint T (T v) := map_smul _ _ _
        _ = ((s⁻¹ : ℝ) : 𝕜) • (LinearMap.adjoint T ∘ₗ T) v := rfl
        _ = ((s⁻¹ : ℝ) : 𝕜) • (((s ^ 2 : ℝ) : 𝕜) • v) := by rw [h_eig]
        _ = (((s⁻¹ : ℝ) : 𝕜) * ((s ^ 2 : ℝ) : 𝕜)) • v := smul_smul _ _ _
        _ = ((s : ℝ) : 𝕜) • v := by
          have h_simp : ((s⁻¹ : ℝ) : 𝕜) * ((s ^ 2 : ℝ) : 𝕜) = ((s : ℝ) : 𝕜) := by
            norm_cast
            field_simp [h_s_ne_zero]
          rw [h_simp]
    -- Milestone 3: Verify that w ≠ 0 by contradiction using T* w = s v.
    have h_w_ne : w ≠ 0 := by
      intro h_w_zero
      have h_sv_zero : ((s : ℝ) : 𝕜) • v = 0 := by
        calc
          ((s : ℝ) : 𝕜) • v = LinearMap.adjoint T w := h_Tadj_w.symm
          _ = LinearMap.adjoint T 0 := by rw [h_w_zero]
          _ = 0 := map_zero _
      have h_v_zero : v = 0 := by
        rcases smul_eq_zero.mp h_sv_zero with h_zero | h_zero
        · exact absurd h_zero h_sk_ne_zero
        · exact h_zero
      exact h_v_ne h_v_zero
    exact ⟨v, w, h_v_ne, h_w_ne, h_Tv, h_Tadj_w⟩
  · -- Backward direction: existence of a Schmidt pair implies s^2 is an eigenvalue of T* T.
    rintro ⟨v, w, h_v_ne, _h_w_ne, h_Tv, h_Tadj_w⟩
    refine ⟨v, h_v_ne, ?_⟩
    calc
      (LinearMap.adjoint T ∘ₗ T) v
          = LinearMap.adjoint T (T v) := rfl
      _ = LinearMap.adjoint T (((s : ℝ) : 𝕜) • w) := by rw [h_Tv]
      _ = ((s : ℝ) : 𝕜) • LinearMap.adjoint T w := map_smul _ _ _
      _ = ((s : ℝ) : 𝕜) • (((s : ℝ) : 𝕜) • v) := by rw [h_Tadj_w]
      _ = (((s : ℝ) : 𝕜) * ((s : ℝ) : 𝕜)) • v := smul_smul _ _ _
      _ = ((s ^ 2 : ℝ) : 𝕜) • v := by
        have h_sq : ((s : ℝ) : 𝕜) * ((s : ℝ) : 𝕜) = ((s ^ 2 : ℝ) : 𝕜) := by
          norm_cast
          ring
        rw [h_sq]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `schmidt_pair_characterization_of_positive_singular_values`
are jointly satisfiable on `EuclideanSpace ℝ (Fin 2)` with the nontrivial operator
`T(x₀, x₁) = (3 x₀, 0)` and `s = 3 > 0`, together with the nonzero Schmidt pair
`v = w = (1, 0)`.
-/
lemma schmidt_pair_characterization_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : ℝ)
      (v w : EuclideanSpace ℝ (Fin 2)),
      0 < s ∧
      v ≠ 0 ∧
      w ≠ 0 ∧
      T v = s • w ∧
      LinearMap.adjoint T w = s • v ∧
      (∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2), T u₁ ≠ T u₂) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((3 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap).smulRight e₀
  have h_e₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp [e₀] at h0
  have h_T_e₀ : T e₀ = (3 : ℝ) • e₀ := by
    ext i
    simp [T, e₀]
  have h_T_adj : LinearMap.adjoint T e₀ = (3 : ℝ) • e₀ := by
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left]
    simp [T, e₀, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
  refine ⟨T, 3, e₀, e₀, by norm_num, h_e₀_ne, h_e₀_ne, h_T_e₀, h_T_adj, ?_⟩
  refine ⟨e₀, e₁, ?_⟩
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  simp [T, e₀, e₁] at h0

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.schmidt_pair_characterization_of_positive_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schmidt_pair_characterization_of_positive_singular_values

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.schmidt_pair_characterization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schmidt_pair_characterization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
