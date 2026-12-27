import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Projection

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 1
# Target: Theorem: Extension of Linear Maps from Subspaces
# Markdown Proof: [[Proof of Extension of Linear Maps from Subspaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3, Section 3A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to an arbitrary scalar field `F` (which subsumes `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`, `[AddCommGroup W]`, and `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Shows that every linear map defined on a subspace `U` of a finite-dimensional
vector space `V` over a field `F` into a vector space `W` over `F` extends to a
linear map defined on all of `V`.
-/
theorem extension_of_linear_maps_from_subspaces
    {F V W : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    [AddCommGroup W]
    [Module F W]
    (U : Submodule F V)
    (S : U →ₗ[F] W) :
    ∃ T : V →ₗ[F] W, ∀ u : U, T u = S u := by
  classical
  -- Milestone 1: Boundary case U = {0_V}.
  by_cases h_bot : U = ⊥
  · refine ⟨0, ?_⟩
    intro u
    have h_u_zero : u = 0 := by
      apply Subtype.ext
      have h_mem : (u : V) ∈ (⊥ : Submodule F V) := h_bot ▸ u.property
      exact (Submodule.mem_bot F).mp h_mem
    calc
      (0 : V →ₗ[F] W) u = 0 := rfl
      _ = S 0 := (map_zero S).symm
      _ = S u := by rw [h_u_zero]
  -- Milestone 2: Boundary case U = V.
  · by_cases h_top : U = ⊤
    · let e : V →ₗ[F] U :=
        { toFun := fun v => ⟨v, h_top ▸ Submodule.mem_top⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine ⟨S.comp e, ?_⟩
      intro u
      rfl
    -- Milestone 3: General case (U ≠ {0_V} and U ≠ V).
    -- Obtain a complementary subspace C of U in V and project onto U along C.
    · obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
      let p : V →ₗ[F] U := U.projectionOnto C hC
      let T : V →ₗ[F] W := S.comp p
      refine ⟨T, ?_⟩
      intro u
      have h_proj : p u = u := Submodule.projectionOnto_apply_left hC u
      calc
        T u = S (p u) := rfl
        _ = S u := by rw [h_proj]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `extension_of_linear_maps_from_subspaces` are
jointly satisfiable by a non-degenerate model: `V = Fin 2 → ℝ`, `W = ℝ`,
`U = {(x, 0) : x ∈ ℝ}`, and `S(x, 0) = x`, which extends to `T(x, y) = x`.
-/
lemma extension_of_linear_maps_from_subspaces_witness :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ)) (S : U →ₗ[ℝ] ℝ) (T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      (∀ u : U, T u = S u) ∧
      ∃ u₁ u₂ : U, S u₁ ≠ S u₂ := by
  let proj0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let proj1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let U : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker proj1
  let S : U →ₗ[ℝ] ℝ := proj0.comp U.subtype
  refine ⟨U, S, proj0, ?_, ?_, ?_, ?_⟩
  · intro h_bot
    have h_mem : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) ∈ U := by
      simp [U, proj1]
    have h_zero : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) = 0 := by
      exact (Submodule.mem_bot ℝ).mp (h_bot ▸ h_mem)
    have h_eval := congrFun h_zero 0
    norm_num at h_eval
  · intro h_top
    have h_mem : (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) ∈ U := by
      exact h_top ▸ Submodule.mem_top
    simp [U, proj1] at h_mem
  · intro u
    rfl
  · refine ⟨⟨0, U.zero_mem⟩,
            ⟨fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0, by simp [U, proj1]⟩, ?_⟩
    simp [S, proj0]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.extension_of_linear_maps_from_subspaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extension_of_linear_maps_from_subspaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.extension_of_linear_maps_from_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extension_of_linear_maps_from_subspaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1
