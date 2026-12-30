-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 7 - Operators on Inner Product Spaces
# Chapter: Chapter 1 - Self-Adjoint and Normal Operators
# Target: Theorem: Four Fundamental Subspace Relations for the Adjoint
# Markdown Proof: [[Proof of Four Fundamental Subspace Relations for the Adjoint]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Theorem 7.6
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses:
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`,
  `[NormedAddCommGroup W]`, `[InnerProductSpace 𝕜 W]`, `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes part (a) directly from positive-definiteness of the inner product and the defining
identity of the adjoint.
-/
private lemma ker_adjoint_eq_range_orthogonal
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) :
    LinearMap.ker (LinearMap.adjoint T) = (LinearMap.range T)ᗮ := by
  ext w
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro hw u hu
    rcases hu with ⟨v, rfl⟩
    rw [← LinearMap.adjoint_inner_right T v w, hw, inner_zero_right]
  · intro hw
    have h_self : @inner 𝕜 V _ (LinearMap.adjoint T w) (LinearMap.adjoint T w) = 0 := by
      rw [LinearMap.adjoint_inner_right T (LinearMap.adjoint T w) w]
      exact hw (T (LinearMap.adjoint T w)) ⟨LinearMap.adjoint T w, rfl⟩
    exact inner_self_eq_zero.mp h_self

-- Zone 5: Primary Target Theorem
/--
Establishes the four fundamental subspace relations relating the kernel and range of a linear map
`T : V →ₗ[𝕜] W` between finite-dimensional inner product spaces to those of its adjoint
`LinearMap.adjoint T`:
(a) `ker (T*) = (range T)ᗮ`,
(b) `range (T*) = (ker T)ᗮ`,
(c) `ker T = (range T*)ᗮ`,
(d) `range T = (ker T*)ᗮ`.
-/
theorem four_fundamental_subspace_relations_for_the_adjoint
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) :
    LinearMap.ker (LinearMap.adjoint T) = (LinearMap.range T)ᗮ ∧
    LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ ∧
    LinearMap.ker T = (LinearMap.range (LinearMap.adjoint T))ᗮ ∧
    LinearMap.range T = (LinearMap.ker (LinearMap.adjoint T))ᗮ := by
  -- Milestone 1: Establish part (a) directly from the defining adjoint identity.
  have h_a : LinearMap.ker (LinearMap.adjoint T) = (LinearMap.range T)ᗮ :=
    ker_adjoint_eq_range_orthogonal T
  -- Milestone 2: Establish part (d) by taking orthogonal complements in (a).
  have h_d : LinearMap.range T = (LinearMap.ker (LinearMap.adjoint T))ᗮ := by
    calc
      LinearMap.range T = (LinearMap.range T)ᗮᗮ :=
        (Submodule.orthogonal_orthogonal (LinearMap.range T)).symm
      _ = (LinearMap.ker (LinearMap.adjoint T))ᗮ := by rw [h_a]
  -- Milestone 3: Establish part (c) by applying (a) to the adjoint and using involution.
  have h_c : LinearMap.ker T = (LinearMap.range (LinearMap.adjoint T))ᗮ := by
    have h_adj := ker_adjoint_eq_range_orthogonal (LinearMap.adjoint T)
    rw [LinearMap.adjoint_adjoint] at h_adj
    exact h_adj
  -- Milestone 4: Establish part (b) by taking orthogonal complements in (c).
  have h_b : LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ := by
    calc
      LinearMap.range (LinearMap.adjoint T)
          = (LinearMap.range (LinearMap.adjoint T))ᗮᗮ :=
            (Submodule.orthogonal_orthogonal (LinearMap.range (LinearMap.adjoint T))).symm
      _ = (LinearMap.ker T)ᗮ := by rw [h_c]
  exact ⟨h_a, h_b, h_c, h_d⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem holds non-trivially on `EuclideanSpace ℝ (Fin 2)` for the orthogonal
projection `T(x₀, x₁) = (x₀, 0)`, which is neither zero nor the identity map.
-/
lemma four_fundamental_subspace_relations_for_the_adjoint_witness :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      T ≠ 0 ∧
      T ≠ LinearMap.id ∧
      LinearMap.ker (LinearMap.adjoint T) = (LinearMap.range T)ᗮ ∧
      LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ ∧
      LinearMap.ker T = (LinearMap.range (LinearMap.adjoint T))ᗮ ∧
      LinearMap.range T = (LinearMap.ker (LinearMap.adjoint T))ᗮ := by
  let e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => !₂[x 0, 0]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  refine ⟨e, ?_, ?_, four_fundamental_subspace_relations_for_the_adjoint e⟩
  · intro h_zero
    have h_val := congrArg (fun f => f (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0) h_zero
    simp [e] at h_val
  · intro h_id
    have h_val := congrArg (fun f => f (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1) h_id
    simp [e] at h_val

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.four_fundamental_subspace_relations_for_the_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_fundamental_subspace_relations_for_the_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.four_fundamental_subspace_relations_for_the_adjoint_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_fundamental_subspace_relations_for_the_adjoint_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
