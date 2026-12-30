-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Theorem: Invariant Subspace Complementarity under the Adjoint
# Markdown Proof: [[Proof of Invariant Subspace Complementarity under the Adjoint]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Result 7.11
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝕜` with `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open Submodule

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (Omitted: standard Mathlib types only)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the forward direction: if `U` is invariant under `T`, then the orthogonal complement
`Uᗮ` is invariant under the adjoint `LinearMap.adjoint T`.
-/
private lemma forward_invariance
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (U : Submodule 𝕜 V)
    (h_inv : ∀ u ∈ U, T u ∈ U) :
    ∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ := by
  intro w hw
  rw [Submodule.mem_orthogonal]
  intro u hu
  have h_tu_mem : T u ∈ U := h_inv u hu
  have h_orth : inner 𝕜 (T u) w = 0 := (Submodule.mem_orthogonal U w).mp hw (T u) h_tu_mem
  calc
    inner 𝕜 u (LinearMap.adjoint T w) = inner 𝕜 (T u) w := by
      exact LinearMap.adjoint_inner_right T u w
    _ = 0 := h_orth

-- Zone 5: Primary Target Theorem
/--
Establishes that a subspace `U` of a finite-dimensional inner product space `V` is invariant under
a linear operator `T` if and only if its orthogonal complement `Uᗮ` is invariant under the adjoint
`LinearMap.adjoint T`.
-/
theorem invariant_subspace_complementarity_adjoint
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (U : Submodule 𝕜 V) :
    (∀ u ∈ U, T u ∈ U) ↔ (∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ) := by
  constructor
  · exact forward_invariance T U
  · intro h_adj_inv
    -- Milestone 1: Apply the forward direction to `T*` and `Uᗮ`.
    have h_double : ∀ v ∈ Uᗮᗮ, LinearMap.adjoint (LinearMap.adjoint T) v ∈ Uᗮᗮ :=
      forward_invariance (LinearMap.adjoint T) Uᗮ h_adj_inv
    -- Milestone 2: Recover `U` and `T` via double orthogonal complement and adjoint involution.
    have h_orth_eq : Uᗮᗮ = U := Submodule.orthogonal_orthogonal U
    have h_adj_eq : LinearMap.adjoint (LinearMap.adjoint T) = T :=
      LinearMap.adjoint_adjoint T
    intro v hv
    have hv_double : v ∈ Uᗮᗮ := by rwa [h_orth_eq]
    have h_res : LinearMap.adjoint (LinearMap.adjoint T) v ∈ Uᗮᗮ := h_double v hv_double
    rw [h_adj_eq, h_orth_eq] at h_res
    exact h_res

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `invariant_subspace_complementarity_adjoint` are jointly
satisfiable by a nontrivial operator on `EuclideanSpace ℝ (Fin 2)` and a proper nonzero invariant
subspace `U = span {(1, 0)}`, where both `U` and `Uᗮ` are simultaneously invariant.
-/
lemma invariant_subspace_complementarity_adjoint_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧
      (∀ u ∈ U, T u ∈ U) ∧
      (∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => (x 0 + x 1) • e₀
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
        ext i
        simp [e₀]
        ring
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
        congr 1
        ring }
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have h_inv : ∀ u ∈ U, T u ∈ U := by
    intro u _
    exact Submodule.smul_mem U (u 0 + u 1) (Submodule.subset_span (Set.mem_singleton e₀))
  have h_adj_inv : ∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ :=
    (invariant_subspace_complementarity_adjoint T U).mp h_inv
  have h_ne_bot : U ≠ ⊥ := by
    intro h_bot
    have he0_mem : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
    rw [h_bot, Submodule.mem_bot] at he0_mem
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he0_mem
    simp [e₀] at h0
  have h_ne_top : U ≠ ⊤ := by
    intro h_top
    have he1_mem : e₁ ∈ U := by rw [h_top]; trivial
    rw [Submodule.mem_span_singleton] at he1_mem
    rcases he1_mem with ⟨r, hr⟩
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hr
    simp [e₀, e₁] at h1
  exact ⟨T, U, h_ne_bot, h_ne_top, h_inv, h_adj_inv⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.invariant_subspace_complementarity_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_complementarity_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.invariant_subspace_complementarity_adjoint_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_complementarity_adjoint_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
