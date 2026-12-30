-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 5 (Singular Value Decomposition)
# Target: Proposition: Structural Properties of the Gram Operator
# Markdown Proof: [[Proof of Structural Properties of the Gram Operator]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 7D
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝔽` equipped with `[RCLike 𝔽]`, unifying `ℝ` and `ℂ`.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`, `[NormedAddCommGroup W]`, `[InnerProductSpace 𝔽 W]`,
  `[FiniteDimensional 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

open scoped InnerProductSpace

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- Not required; the Gram operator `T.adjoint ∘ₗ T` is constructed directly from Mathlib primitives.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the range of the adjoint equals the orthogonal complement of the kernel
in finite-dimensional inner product spaces.
-/
private lemma range_adjoint_eq_ker_orthogonal
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ := by
  have h_orth : (LinearMap.range (LinearMap.adjoint T))ᗮ = LinearMap.ker T := by
    ext v
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro hv
      have h_self : ⟪T v, T v⟫_𝔽 = 0 := by
        calc
          ⟪T v, T v⟫_𝔽 = ⟪LinearMap.adjoint T (T v), v⟫_𝔽 :=
            (LinearMap.adjoint_inner_left T v (T v)).symm
          _ = 0 := hv (LinearMap.adjoint T (T v)) ⟨T v, rfl⟩
      exact inner_self_eq_zero.mp h_self
    · intro hv u hu
      rcases hu with ⟨w, rfl⟩
      calc
        ⟪LinearMap.adjoint T w, v⟫_𝔽 = ⟪w, T v⟫_𝔽 :=
          LinearMap.adjoint_inner_left T v w
        _ = ⟪w, (0 : W)⟫_𝔽 := by rw [hv]
        _ = 0 := inner_zero_right w
  calc
    LinearMap.range (LinearMap.adjoint T)
        = (LinearMap.range (LinearMap.adjoint T))ᗮᗮ := (Submodule.orthogonal_orthogonal _).symm
    _ = (LinearMap.ker T)ᗮ := by rw [h_orth]

/--
Establishes that the Gram operator `T.adjoint ∘ₗ T` is self-adjoint (symmetric).
-/
private lemma gram_is_symmetric
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    (LinearMap.adjoint T ∘ₗ T).IsSymmetric := by
  intro u v
  calc
    ⟪(LinearMap.adjoint T ∘ₗ T) u, v⟫_𝔽
        = ⟪LinearMap.adjoint T (T u), v⟫_𝔽 := rfl
    _ = ⟪T u, T v⟫_𝔽 := LinearMap.adjoint_inner_left T v (T u)
    _ = ⟪u, LinearMap.adjoint T (T v)⟫_𝔽 := (LinearMap.adjoint_inner_right T u (T v)).symm
    _ = ⟪u, (LinearMap.adjoint T ∘ₗ T) v⟫_𝔽 := rfl

-- Zone 5: Primary Target Theorem
/--
Establishes the structural properties of the Gram operator `T* T` for a linear map `T : V →ₗ[𝔽] W`
between finite-dimensional inner product spaces over `𝔽 ∈ {ℝ, ℂ}`:
(a) `T* T` is a positive operator on `V` (self-adjoint with nonnegative quadratic form);
(b) `ker (T* T) = ker T`;
(c) `range (T* T) = range T*`;
(d) `finrank 𝔽 (range T) = finrank 𝔽 (range T*) = finrank 𝔽 (range (T* T))`.
-/
theorem structural_properties_of_the_gram_operator
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    (LinearMap.adjoint T ∘ₗ T).IsPositive ∧
    LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T ∧
    LinearMap.range (LinearMap.adjoint T ∘ₗ T) = LinearMap.range (LinearMap.adjoint T) ∧
    Module.finrank 𝔽 (LinearMap.range T) =
      Module.finrank 𝔽 (LinearMap.range (LinearMap.adjoint T)) ∧
    Module.finrank 𝔽 (LinearMap.range (LinearMap.adjoint T)) =
      Module.finrank 𝔽 (LinearMap.range (LinearMap.adjoint T ∘ₗ T)) := by
  -- Part (a): Positivity of `T* T`.
  have h_symm : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := gram_is_symmetric T
  have h_pos : (LinearMap.adjoint T ∘ₗ T).IsPositive := by
    refine ⟨h_symm, ?_⟩
    intro v
    have h_inner : ⟪(LinearMap.adjoint T ∘ₗ T) v, v⟫_𝔽 = ⟪T v, T v⟫_𝔽 :=
      LinearMap.adjoint_inner_left T v (T v)
    rw [h_inner]
    have h_norm : RCLike.re ⟪T v, T v⟫_𝔽 = ‖T v‖ ^ 2 := by
      simp
    rw [h_norm]
    positivity
  -- Part (b): Kernel equality `ker (T* T) = ker T`.
  have h_ker : LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T := by
    ext v
    constructor
    · intro hv
      rw [LinearMap.mem_ker] at hv ⊢
      have h_inner : ⟪T v, T v⟫_𝔽 = 0 := by
        calc
          ⟪T v, T v⟫_𝔽 = ⟪LinearMap.adjoint T (T v), v⟫_𝔽 :=
            (LinearMap.adjoint_inner_left T v (T v)).symm
          _ = ⟪(LinearMap.adjoint T ∘ₗ T) v, v⟫_𝔽 := rfl
          _ = ⟪(0 : V), v⟫_𝔽 := by rw [hv]
          _ = 0 := inner_zero_left v
      exact inner_self_eq_zero.mp h_inner
    · intro hv
      rw [LinearMap.mem_ker] at hv ⊢
      change LinearMap.adjoint T (T v) = 0
      rw [hv, map_zero]
  -- Part (c): Range equality `range (T* T) = range T*`.
  have h_range :
      LinearMap.range (LinearMap.adjoint T ∘ₗ T) = LinearMap.range (LinearMap.adjoint T) := by
    have h_adj_gram : LinearMap.adjoint (LinearMap.adjoint T ∘ₗ T) = LinearMap.adjoint T ∘ₗ T := by
      calc
        LinearMap.adjoint (LinearMap.adjoint T ∘ₗ T)
            = LinearMap.adjoint T ∘ₗ LinearMap.adjoint (LinearMap.adjoint T) :=
              LinearMap.adjoint_comp (LinearMap.adjoint T) T
        _ = LinearMap.adjoint T ∘ₗ T := by rw [LinearMap.adjoint_adjoint]
    calc
      LinearMap.range (LinearMap.adjoint T ∘ₗ T)
          = LinearMap.range (LinearMap.adjoint (LinearMap.adjoint T ∘ₗ T)) := by
            rw [h_adj_gram]
      _ = (LinearMap.ker (LinearMap.adjoint T ∘ₗ T))ᗮ :=
            range_adjoint_eq_ker_orthogonal (LinearMap.adjoint T ∘ₗ T)
      _ = (LinearMap.ker T)ᗮ := by rw [h_ker]
      _ = LinearMap.range (LinearMap.adjoint T) := (range_adjoint_eq_ker_orthogonal T).symm
  -- Part (d): Rank equality `finrank (range T) = finrank (range T*) = finrank (range (T* T))`.
  have h_rank_adj_gram :
      Module.finrank 𝔽 (LinearMap.range (LinearMap.adjoint T)) =
      Module.finrank 𝔽 (LinearMap.range (LinearMap.adjoint T ∘ₗ T)) := by
    rw [h_range]
  have h_rank_T_adj :
      Module.finrank 𝔽 (LinearMap.range T) =
      Module.finrank 𝔽 (LinearMap.range (LinearMap.adjoint T)) := by
    have h_range_T : LinearMap.range T = (LinearMap.ker (LinearMap.adjoint T))ᗮ := by
      calc
        LinearMap.range T = LinearMap.range (LinearMap.adjoint (LinearMap.adjoint T)) := by
          rw [LinearMap.adjoint_adjoint]
        _ = (LinearMap.ker (LinearMap.adjoint T))ᗮ :=
          range_adjoint_eq_ker_orthogonal (LinearMap.adjoint T)
    have h_add_orth :
        Module.finrank 𝔽 (LinearMap.ker (LinearMap.adjoint T)) +
        Module.finrank 𝔽 (LinearMap.ker (LinearMap.adjoint T))ᗮ =
        Module.finrank 𝔽 W :=
      Submodule.finrank_add_finrank_orthogonal (LinearMap.ker (LinearMap.adjoint T))
    have h_add_rn :
        Module.finrank 𝔽 (LinearMap.range (LinearMap.adjoint T)) +
        Module.finrank 𝔽 (LinearMap.ker (LinearMap.adjoint T)) =
        Module.finrank 𝔽 W :=
      LinearMap.finrank_range_add_finrank_ker (LinearMap.adjoint T)
    rw [h_range_T]
    omega
  exact ⟨h_pos, h_ker, h_range, h_rank_T_adj, h_rank_adj_gram⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem applies to a non-trivial concrete linear map
`T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)` defined by
`T (x₀, x₁) = (x₀, 0, 0)`, which has `T ≠ 0` and non-trivial kernel and range.
-/
lemma structural_properties_of_the_gram_operator_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      T ≠ 0 ∧
      (LinearMap.adjoint T ∘ₗ T).IsPositive ∧
      LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T ∧
      LinearMap.range (LinearMap.adjoint T ∘ₗ T) = LinearMap.range (LinearMap.adjoint T) ∧
      Module.finrank ℝ (LinearMap.range T) =
        Module.finrank ℝ (LinearMap.range (LinearMap.adjoint T)) ∧
      Module.finrank ℝ (LinearMap.range (LinearMap.adjoint T)) =
        Module.finrank ℝ (LinearMap.range (LinearMap.adjoint T ∘ₗ T)) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then x.ofLp 0 else 0)
      map_add' := fun x y => by
        ext i
        by_cases h : i = 0 <;> simp [h]
      map_smul' := fun c x => by
        ext i
        by_cases h : i = 0 <;> simp [h] }
  have h_ne : T ≠ 0 := by
    intro h_zero
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 1 else 0)
    have h_eval : T e0 = 0 := by rw [h_zero]; rfl
    have h_coord : (T e0).ofLp 0 = 0 := congr_arg (fun v => v.ofLp 0) h_eval
    simp [T, e0] at h_coord
  exact ⟨T, h_ne, structural_properties_of_the_gram_operator T⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.structural_properties_of_the_gram_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_properties_of_the_gram_operator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.structural_properties_of_the_gram_operator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_properties_of_the_gram_operator_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
