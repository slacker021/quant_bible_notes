import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Proposition: Linearity of the Adjoint Map
# Markdown Proof: [[Proof of Linearity of the Adjoint Map]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 7A, Definition 7.2 / Theorem 7.6 (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, `[NormedAddCommGroup W]`,
  `[InnerProductSpace 𝕜 W]`, `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 1: Targeted Imports (placed before module docstring per Lean 4 syntax)

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes uniqueness of the representing vector in an inner product space:
if two vectors have identical inner products with every vector in `V`, they are equal.
-/
private lemma eq_of_inner_eq_right
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {u₁ u₂ : V}
    (h_eq : ∀ v : V, @inner 𝕜 V _ v u₁ = @inner 𝕜 V _ v u₂) :
    u₁ = u₂ := by
  exact ext_inner_left 𝕜 h_eq

-- Zone 5: Primary Target Theorem
/--
Establishes additivity of the adjoint map `T* : W → V` for a linear map `T : V →ₗ[𝕜] W`
between finite-dimensional inner product spaces over `𝕜 ∈ {ℝ, ℂ}`.
-/
theorem adjoint_map_add
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (w₁ w₂ : W) :
    LinearMap.adjoint T (w₁ + w₂) = LinearMap.adjoint T w₁ + LinearMap.adjoint T w₂ := by
  -- Milestone 1: Verify the inner product identity for every `v ∈ V`.
  have h_inner : ∀ v : V,
      @inner 𝕜 V _ v (LinearMap.adjoint T (w₁ + w₂)) =
        @inner 𝕜 V _ v (LinearMap.adjoint T w₁ + LinearMap.adjoint T w₂) := by
    intro v
    calc
      @inner 𝕜 V _ v (LinearMap.adjoint T (w₁ + w₂))
          = @inner 𝕜 W _ (T v) (w₁ + w₂) := by
            exact (LinearMap.adjoint_inner_right T v (w₁ + w₂))
      _ = @inner 𝕜 W _ (T v) w₁ + @inner 𝕜 W _ (T v) w₂ := by
            exact inner_add_right (T v) w₁ w₂
      _ = @inner 𝕜 V _ v (LinearMap.adjoint T w₁) +
            @inner 𝕜 V _ v (LinearMap.adjoint T w₂) := by
            rw [← LinearMap.adjoint_inner_right T v w₁, ← LinearMap.adjoint_inner_right T v w₂]
      _ = @inner 𝕜 V _ v (LinearMap.adjoint T w₁ + LinearMap.adjoint T w₂) := by
            exact (inner_add_right v (LinearMap.adjoint T w₁) (LinearMap.adjoint T w₂)).symm
  -- Milestone 2: Apply Riesz uniqueness to conclude equality in `V`.
  exact eq_of_inner_eq_right h_inner

/--
Establishes homogeneity of the adjoint map `T* : W → V` for a linear map `T : V →ₗ[𝕜] W`
between finite-dimensional inner product spaces over `𝕜 ∈ {ℝ, ℂ}`.
-/
theorem adjoint_map_smul
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (c : 𝕜)
    (w : W) :
    LinearMap.adjoint T (c • w) = c • LinearMap.adjoint T w := by
  -- Milestone 1: Verify the inner product identity for every `v ∈ V`.
  have h_inner : ∀ v : V,
      @inner 𝕜 V _ v (LinearMap.adjoint T (c • w)) =
        @inner 𝕜 V _ v (c • LinearMap.adjoint T w) := by
    intro v
    calc
      @inner 𝕜 V _ v (LinearMap.adjoint T (c • w))
          = @inner 𝕜 W _ (T v) (c • w) := by
            exact LinearMap.adjoint_inner_right T v (c • w)
      _ = c * @inner 𝕜 W _ (T v) w := by
            exact inner_smul_right (T v) w c
      _ = c * @inner 𝕜 V _ v (LinearMap.adjoint T w) := by
            rw [← LinearMap.adjoint_inner_right T v w]
      _ = @inner 𝕜 V _ v (c • LinearMap.adjoint T w) := by
            exact (inner_smul_right v (LinearMap.adjoint T w) c).symm
  -- Milestone 2: Apply Riesz uniqueness to conclude equality in `V`.
  exact eq_of_inner_eq_right h_inner

/--
Establishes that the adjoint map `T*` satisfies both additivity and homogeneity,
so it is a linear map from `W` to `V`.
-/
theorem linearity_of_the_adjoint_map
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) :
    (∀ w₁ w₂ : W,
      LinearMap.adjoint T (w₁ + w₂) = LinearMap.adjoint T w₁ + LinearMap.adjoint T w₂) ∧
    (∀ (c : 𝕜) (w : W),
      LinearMap.adjoint T (c • w) = c • LinearMap.adjoint T w) := by
  exact ⟨adjoint_map_add T, adjoint_map_smul T⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the adjoint map exhibits a non-trivial, non-zero linear map on `ℝ²`
satisfying both additivity and homogeneity, matching the witness in the Markdown proof:
`T(x₁, x₂) = (x₁ + 2x₂, 3x₁)`.
-/
lemma linearity_of_the_adjoint_map_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      LinearMap.adjoint T ≠ 0 ∧
      (∀ w₁ w₂,
        LinearMap.adjoint T (w₁ + w₂) = LinearMap.adjoint T w₁ + LinearMap.adjoint T w₂) ∧
      (∀ (c : ℝ) w,
        LinearMap.adjoint T (c • w) = c • LinearMap.adjoint T w) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x =>
        WithLp.toLp 2 (fun i : Fin 2 =>
          if i = 0 then x 0 + 2 * x 1 else 3 * x 0)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }
  refine ⟨T, ?_, ?_, adjoint_map_add T, adjoint_map_smul T⟩
  · intro h_zero
    have h_val : (T (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0))) 0 = 0 := by
      simp [h_zero]
    simp [T] at h_val
  · intro h_zero
    have h_inner :
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _
          (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0))
          (LinearMap.adjoint T
            (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0))) = 0 := by
      simp [h_zero]
    rw [LinearMap.adjoint_inner_right] at h_inner
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h_inner

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_map_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_map_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_map_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_map_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.linearity_of_the_adjoint_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_the_adjoint_map

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.linearity_of_the_adjoint_map_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_the_adjoint_map_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
