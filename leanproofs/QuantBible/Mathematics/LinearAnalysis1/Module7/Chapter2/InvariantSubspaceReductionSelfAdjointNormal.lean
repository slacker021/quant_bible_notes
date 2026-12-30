-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.InvariantSubspaceComplementarityAdjoint
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.NormEqualityCharacterizationOfNormalOperators

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 2 (The Spectral Theorem)
# Target: Theorem: Invariant Subspace Reduction for Self-Adjoint and Normal Operators
# Markdown Proof: [[Proof of Invariant Subspace Reduction for Self-Adjoint and Normal Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝕜` with `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

open Submodule
open QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (Omitted: standard Mathlib types only)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the adjoint of a restricted linear operator on a subspace `W` that is invariant
under both `T` and `LinearMap.adjoint T`.
-/
private lemma adjoint_restrict_eq_restrict_adjoint
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (W : Submodule 𝕜 V)
    (h_inv : ∀ w ∈ W, T w ∈ W)
    (h_adj_inv : ∀ w ∈ W, LinearMap.adjoint T w ∈ W) :
    LinearMap.adjoint (T.restrict h_inv) = (LinearMap.adjoint T).restrict h_adj_inv := by
  apply LinearMap.ext
  intro w₁
  apply ext_inner_right 𝕜
  intro w₂
  calc
    inner 𝕜 (LinearMap.adjoint (T.restrict h_inv) w₁) w₂
        = inner 𝕜 w₁ (T.restrict h_inv w₂) := by
            rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_adjoint]
    _ = inner 𝕜 (w₁ : V) (T w₂) := rfl
    _ = inner 𝕜 (LinearMap.adjoint T w₁) (w₂ : V) := by
          rw [LinearMap.adjoint_inner_left]
    _ = inner 𝕜 ((LinearMap.adjoint T).restrict h_adj_inv w₁) w₂ := rfl

/--
Decomposes the squared norm of any vector `v` along orthonormal bases of a subspace `U` and its
orthogonal complement `Uᗮ` in a finite-dimensional inner product space.
-/
private lemma norm_sq_eq_sum_onb_add_orth
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (U : Submodule 𝕜 V)
    (e : OrthonormalBasis (Fin (Module.finrank 𝕜 U)) 𝕜 U)
    (f : OrthonormalBasis (Fin (Module.finrank 𝕜 Uᗮ)) 𝕜 Uᗮ)
    (v : V) :
    ‖v‖ ^ 2 =
      (∑ i, ‖inner 𝕜 (e i : V) v‖ ^ 2) + (∑ r, ‖inner 𝕜 (f r : V) v‖ ^ 2) := by
  let u : U := U.orthogonalProjectionOnto v
  let w : Uᗮ := Uᗮ.orthogonalProjectionOnto v
  have h_decomp : v = (u : V) + (w : V) := by
    exact (U.starProjection_add_starProjection_orthogonal v).symm
  have h_orth : inner 𝕜 (u : V) (w : V) = 0 :=
    (Submodule.mem_orthogonal U (w : V)).mp w.property (u : V) u.property
  have h_pyth : ‖v‖ ^ 2 = ‖(u : V)‖ ^ 2 + ‖(w : V)‖ ^ 2 := by
    rw [h_decomp]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u : V) (w : V) h_orth
  have h_u_sum : ‖(u : V)‖ ^ 2 = ∑ i, ‖inner 𝕜 (e i : V) v‖ ^ 2 := by
    calc
      ‖(u : V)‖ ^ 2 = ‖u‖ ^ 2 := rfl
      _ = ∑ i, ‖inner 𝕜 (e i) u‖ ^ 2 := (e.sum_sq_norm_inner_right u).symm
      _ = ∑ i, ‖inner 𝕜 (e i : V) v‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h_inner : inner 𝕜 (e i : V) v = inner 𝕜 (e i : V) (u : V) := by
              rw [h_decomp, inner_add_right]
              have h_zero : inner 𝕜 (e i : V) (w : V) = 0 :=
                (Submodule.mem_orthogonal U (w : V)).mp w.property (e i : V) (e i).property
              rw [h_zero, add_zero]
            rw [h_inner]
            rfl
  have h_w_sum : ‖(w : V)‖ ^ 2 = ∑ r, ‖inner 𝕜 (f r : V) v‖ ^ 2 := by
    calc
      ‖(w : V)‖ ^ 2 = ‖w‖ ^ 2 := rfl
      _ = ∑ r, ‖inner 𝕜 (f r) w‖ ^ 2 := (f.sum_sq_norm_inner_right w).symm
      _ = ∑ r, ‖inner 𝕜 (f r : V) v‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have h_inner : inner 𝕜 (f r : V) v = inner 𝕜 (f r : V) (w : V) := by
              rw [h_decomp, inner_add_right]
              have h_zero : inner 𝕜 (f r : V) (u : V) = 0 := by
                rw [inner_eq_zero_symm]
                exact (Submodule.mem_orthogonal U (f r : V)).mp (f r).property (u : V) u.property
              rw [h_zero, zero_add]
            rw [h_inner]
            rfl
  rw [h_pyth, h_u_sum, h_w_sum]

/--
Shows that if a normal operator `T` leaves a subspace `U` invariant, then its adjoint
`LinearMap.adjoint T` also leaves `U` invariant.
-/
private lemma normal_invariant_subspace_adj_inv
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (U : Submodule 𝕜 V)
    (h_normal : T ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ T)
    (h_inv : ∀ u ∈ U, T u ∈ U) :
    ∀ u ∈ U, LinearMap.adjoint T u ∈ U := by
  let e : OrthonormalBasis (Fin (Module.finrank 𝕜 U)) 𝕜 U := stdOrthonormalBasis 𝕜 U
  let f : OrthonormalBasis (Fin (Module.finrank 𝕜 Uᗮ)) 𝕜 Uᗮ := stdOrthonormalBasis 𝕜 Uᗮ
  -- Milestone 1: Apply the norm-equality characterization of normal operators.
  have h_norm_eq : ∀ v : V, ‖T v‖ = ‖LinearMap.adjoint T v‖ :=
    (normal_iff_norm_eq_adjoint_norm T).mp h_normal.symm
  -- Milestone 2: Expand ‖T (e j)‖^2 and ‖T* (e j)‖^2 in the concatenated orthonormal basis.
  have h_Te_sq : ∀ j, ‖T (e j : V)‖ ^ 2 = ∑ i, ‖inner 𝕜 (e i : V) (T (e j : V))‖ ^ 2 := by
    intro j
    rw [norm_sq_eq_sum_onb_add_orth U e f (T (e j : V))]
    have h_orth_sum : ∑ r, ‖inner 𝕜 (f r : V) (T (e j : V))‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have h_mem : T (e j : V) ∈ U := h_inv (e j : V) (e j).property
      have h_zero : inner 𝕜 (f r : V) (T (e j : V)) = 0 := by
        rw [inner_eq_zero_symm]
        exact (Submodule.mem_orthogonal U (f r : V)).mp (f r).property (T (e j : V)) h_mem
      simp [h_zero]
    rw [h_orth_sum, add_zero]
  have h_adj_sum_eq :
      ∑ j, ‖LinearMap.adjoint T (e j : V)‖ ^ 2 =
        (∑ i, ‖T (e i : V)‖ ^ 2) +
          ∑ j, ∑ r, ‖inner 𝕜 (f r : V) (LinearMap.adjoint T (e j : V))‖ ^ 2 := by
    calc
      ∑ j, ‖LinearMap.adjoint T (e j : V)‖ ^ 2
          = ∑ j, ((∑ i, ‖inner 𝕜 (e i : V) (LinearMap.adjoint T (e j : V))‖ ^ 2) +
              (∑ r, ‖inner 𝕜 (f r : V) (LinearMap.adjoint T (e j : V))‖ ^ 2)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              exact norm_sq_eq_sum_onb_add_orth U e f (LinearMap.adjoint T (e j : V))
      _ = (∑ j, ∑ i, ‖inner 𝕜 (e i : V) (LinearMap.adjoint T (e j : V))‖ ^ 2) +
            (∑ j, ∑ r, ‖inner 𝕜 (f r : V) (LinearMap.adjoint T (e j : V))‖ ^ 2) :=
            Finset.sum_add_distrib
      _ = (∑ i, ∑ j, ‖inner 𝕜 (e j : V) (T (e i : V))‖ ^ 2) +
            (∑ j, ∑ r, ‖inner 𝕜 (f r : V) (LinearMap.adjoint T (e j : V))‖ ^ 2) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [LinearMap.adjoint_inner_right, norm_inner_symm]
      _ = (∑ i, ‖T (e i : V)‖ ^ 2) +
            (∑ j, ∑ r, ‖inner 𝕜 (f r : V) (LinearMap.adjoint T (e j : V))‖ ^ 2) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => (h_Te_sq i).symm
  -- Milestone 3: Cancel equal norm sums using normality to force every cross-term to zero.
  have h_cross_sum_zero :
      ∑ j, ∑ r, ‖inner 𝕜 (f r : V) (LinearMap.adjoint T (e j : V))‖ ^ 2 = 0 := by
    have h_lhs_eq : ∑ j, ‖LinearMap.adjoint T (e j : V)‖ ^ 2 = ∑ i, ‖T (e i : V)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_norm_eq (e j : V)]
    linarith [h_adj_sum_eq, h_lhs_eq]
  have h_cross_zero :
      ∀ j r, inner 𝕜 (f r : V) (LinearMap.adjoint T (e j : V)) = 0 := by
    intro j r
    have h_inner_sum_zero :
        ∑ r', ‖inner 𝕜 (f r' : V) (LinearMap.adjoint T (e j : V))‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp h_cross_sum_zero j (Finset.mem_univ j)
    have h_term_zero : ‖inner 𝕜 (f r : V) (LinearMap.adjoint T (e j : V))‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        h_inner_sum_zero r (Finset.mem_univ r)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_term_zero)
  -- Milestone 4: Deduce T* (e j) ∈ Uᗮᗮ = U, and conclude by linearity on the span of e.
  have h_basis_mem : ∀ j, LinearMap.adjoint T (e j : V) ∈ U := by
    intro j
    have h_mem_dd : LinearMap.adjoint T (e j : V) ∈ Uᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw_exp : (⟨w, hw⟩ : Uᗮ) = ∑ r, inner 𝕜 (f r) ⟨w, hw⟩ • f r :=
        (f.sum_repr' ⟨w, hw⟩).symm
      have hw_val : w = ∑ r, inner 𝕜 (f r : V) w • (f r : V) := by
        have := congr_arg Subtype.val hw_exp
        simpa using this
      rw [hw_val, sum_inner]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [inner_smul_left, h_cross_zero j r, mul_zero]
    rwa [Submodule.orthogonal_orthogonal] at h_mem_dd
  intro u hu
  have hu_exp : (⟨u, hu⟩ : U) = ∑ j, inner 𝕜 (e j) ⟨u, hu⟩ • e j :=
    (e.sum_repr' ⟨u, hu⟩).symm
  have hu_val : u = ∑ j, inner 𝕜 (e j : V) u • (e j : V) := by
    have := congr_arg Subtype.val hu_exp
    simpa using this
  rw [hu_val, map_sum]
  exact Submodule.sum_mem U fun j _ => by
    rw [map_smul]
    exact Submodule.smul_mem U _ (h_basis_mem j)

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes invariant subspace reduction for a self-adjoint operator `T` on a finite-dimensional
inner product space: if `U` is invariant under `T`, then `Uᗮ` is invariant under `T`, and the
restrictions `T|_U` and `T|_{Uᗮ}` are both self-adjoint.
-/
theorem self_adjoint_invariant_subspace_reduction
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (U : Submodule 𝕜 V)
    (h_sa : LinearMap.adjoint T = T)
    (h_inv : ∀ u ∈ U, T u ∈ U) :
    ∃ (h_orth_inv : ∀ w ∈ Uᗮ, T w ∈ Uᗮ),
      LinearMap.adjoint (T.restrict h_inv) = T.restrict h_inv ∧
      LinearMap.adjoint (T.restrict h_orth_inv) = T.restrict h_orth_inv := by
  -- Milestone 1: Deduce invariance of Uᗮ under T from complementarity and T* = T.
  have h_orth_adj : ∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ :=
    (invariant_subspace_complementarity_adjoint T U).mp h_inv
  have h_orth_inv : ∀ w ∈ Uᗮ, T w ∈ Uᗮ := by
    intro w hw
    simpa [h_sa] using h_orth_adj w hw
  -- Milestone 2: Prove self-adjointness of T|_U and T|_{Uᗮ}.
  have h_adj_U : ∀ u ∈ U, LinearMap.adjoint T u ∈ U := by
    intro u hu
    simpa [h_sa] using h_inv u hu
  refine ⟨h_orth_inv, ?_, ?_⟩
  · rw [adjoint_restrict_eq_restrict_adjoint T U h_inv h_adj_U]
    apply LinearMap.ext
    intro u
    exact Subtype.ext (by simp [h_sa])
  · rw [adjoint_restrict_eq_restrict_adjoint T Uᗮ h_orth_inv h_orth_adj]
    apply LinearMap.ext
    intro w
    exact Subtype.ext (by simp [h_sa])

/--
Establishes invariant subspace reduction for a normal operator `T` on a finite-dimensional
inner product space: if `U` is invariant under `T`, then `U` is invariant under `T*`, `Uᗮ` is
invariant under both `T` and `T*`, the adjoint of each restriction equals the restriction of `T*`,
and both `T|_U` and `T|_{Uᗮ}` are normal.
-/
theorem normal_invariant_subspace_reduction
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (U : Submodule 𝕜 V)
    (h_normal : T ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ T)
    (h_inv : ∀ u ∈ U, T u ∈ U) :
    ∃ (h_adj_inv : ∀ u ∈ U, LinearMap.adjoint T u ∈ U)
      (h_orth_inv : ∀ w ∈ Uᗮ, T w ∈ Uᗮ)
      (h_orth_adj_inv : ∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ),
      LinearMap.adjoint (T.restrict h_inv) = (LinearMap.adjoint T).restrict h_adj_inv ∧
      LinearMap.adjoint (T.restrict h_orth_inv) = (LinearMap.adjoint T).restrict h_orth_adj_inv ∧
      (T.restrict h_inv) ∘ₗ LinearMap.adjoint (T.restrict h_inv) =
        LinearMap.adjoint (T.restrict h_inv) ∘ₗ (T.restrict h_inv) ∧
      (T.restrict h_orth_inv) ∘ₗ LinearMap.adjoint (T.restrict h_orth_inv) =
        LinearMap.adjoint (T.restrict h_orth_inv) ∘ₗ (T.restrict h_orth_inv) := by
  -- Milestone 1: Prove invariance of U under T*.
  have h_adj_inv : ∀ u ∈ U, LinearMap.adjoint T u ∈ U :=
    normal_invariant_subspace_adj_inv T U h_normal h_inv
  -- Milestone 2: Deduce invariance of Uᗮ under T and T*.
  have h_orth_adj_inv : ∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ :=
    (invariant_subspace_complementarity_adjoint T U).mp h_inv
  have h_orth_inv : ∀ w ∈ Uᗮ, T w ∈ Uᗮ := by
    have h_double := (invariant_subspace_complementarity_adjoint (LinearMap.adjoint T) U).mp
      h_adj_inv
    intro w hw
    have hw_res := h_double w hw
    rwa [LinearMap.adjoint_adjoint] at hw_res
  -- Milestone 3: Identify the adjoint of each restriction and verify normality.
  have h_adj_res_U :
      LinearMap.adjoint (T.restrict h_inv) = (LinearMap.adjoint T).restrict h_adj_inv :=
    adjoint_restrict_eq_restrict_adjoint T U h_inv h_adj_inv
  have h_adj_res_orth :
      LinearMap.adjoint (T.restrict h_orth_inv) = (LinearMap.adjoint T).restrict h_orth_adj_inv :=
    adjoint_restrict_eq_restrict_adjoint T Uᗮ h_orth_inv h_orth_adj_inv
  refine ⟨h_adj_inv, h_orth_inv, h_orth_adj_inv, h_adj_res_U, h_adj_res_orth, ?_, ?_⟩
  · rw [h_adj_res_U]
    apply LinearMap.ext
    intro u
    exact Subtype.ext (congrArg (fun f : V →ₗ[𝕜] V => f (u : V)) h_normal)
  · rw [h_adj_res_orth]
    apply LinearMap.ext
    intro w
    exact Subtype.ext (congrArg (fun f : V →ₗ[𝕜] V => f (w : V)) h_normal)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the self-adjoint reduction theorem is non-vacuously satisfied on
`EuclideanSpace ℝ (Fin 3)` by the diagonal operator `T₁(x₁, x₂, x₃) = (2x₁, 3x₂, 3x₃)` and
the proper nonzero invariant subspace `U = span {(1, 0, 0)}`.
-/
lemma self_adjoint_invariant_subspace_reduction_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (U : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧
      LinearMap.adjoint T = T ∧
      (∀ u ∈ U, T u ∈ U) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun i => if i = 0 then 2 * x 0 else 3 * x i)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp <;> ring }
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e₀}
  have h_sa : LinearMap.adjoint T = T := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left]
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring
  have h_inv : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    rw [Submodule.mem_span_singleton] at hu ⊢
    rcases hu with ⟨c, rfl⟩
    refine ⟨2 * c, ?_⟩
    ext i
    fin_cases i <;> (simp [T, e₀]; try ring)
  have h_ne_bot : U ≠ ⊥ := by
    intro h_bot
    have he0 : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
    rw [h_bot, Submodule.mem_bot] at he0
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he0
    simp [e₀] at h0
  have h_ne_top : U ≠ ⊤ := by
    intro h_top
    have he1 : e₁ ∈ U := by rw [h_top]; trivial
    rw [Submodule.mem_span_singleton] at he1
    rcases he1 with ⟨c, hc⟩
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
    simp [e₀, e₁] at h1
  exact ⟨T, U, h_ne_bot, h_ne_top, h_sa, h_inv⟩

/--
Certifies that the normal reduction theorem is non-vacuously satisfied on
`EuclideanSpace ℝ (Fin 3)` by the non-self-adjoint normal operator
`T₂(x₁, x₂, x₃) = (2x₁, -x₃, x₂)` and the proper nonzero invariant subspace
`U = span {(1, 0, 0)}`.
-/
lemma normal_invariant_subspace_reduction_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (U : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧
      T ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ T ∧
      (∀ u ∈ U, T u ∈ U) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun i => if i = 0 then 2 * x 0 else if i = 1 then -x 2 else x 1)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp <;> ring }
  let T_adj : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun i => if i = 0 then 2 * x 0 else if i = 1 then x 2 else -x 1)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp <;> ring }
  have h_adj : LinearMap.adjoint T = T_adj := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left]
    simp [T, T_adj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring
  have h_normal : T ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ T := by
    rw [h_adj]
    ext x i
    fin_cases i <;> simp [T, T_adj]
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e₀}
  have h_inv : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    rw [Submodule.mem_span_singleton] at hu ⊢
    rcases hu with ⟨c, rfl⟩
    refine ⟨2 * c, ?_⟩
    ext i
    fin_cases i <;> (simp [T, e₀]; try ring)
  have h_ne_bot : U ≠ ⊥ := by
    intro h_bot
    have he0 : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
    rw [h_bot, Submodule.mem_bot] at he0
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he0
    simp [e₀] at h0
  have h_ne_top : U ≠ ⊤ := by
    intro h_top
    have he1 : e₁ ∈ U := by rw [h_top]; trivial
    rw [Submodule.mem_span_singleton] at he1
    rcases he1 with ⟨c, hc⟩
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
    simp [e₀, e₁] at h1
  exact ⟨T, U, h_ne_bot, h_ne_top, h_normal, h_inv⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.self_adjoint_invariant_subspace_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_invariant_subspace_reduction

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.normal_invariant_subspace_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_invariant_subspace_reduction

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.self_adjoint_invariant_subspace_reduction_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_invariant_subspace_reduction_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.normal_invariant_subspace_reduction_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_invariant_subspace_reduction_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
