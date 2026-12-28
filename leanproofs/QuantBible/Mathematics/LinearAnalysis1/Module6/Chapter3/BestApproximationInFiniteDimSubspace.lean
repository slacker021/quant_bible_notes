import Mathlib

/-!
# Best Approximation in a Finite-Dimensional Subspace

Formalization of the proof in:
`src/Mathematics/Linear Analysis 1/Module 6 - Inner Product Spaces/Proofs and Derivations/`
`Chapter 3/Proof of Best Approximation in a Finite-Dimensional Subspace.md`

Let `𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`), `V` an arbitrary (not necessarily finite-dimensional)
inner product space over `𝕜`, `U` a finite-dimensional subspace of `V` with orthogonal projection
`P_U = U.starProjection : V →L[𝕜] V`, `v ∈ V`, and `u ∈ U`. Then:
`‖v - P_U v‖ ≤ ‖v - u‖`, with equality if and only if `u = P_U v`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace

section Main

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- **Boundary Case (`U = ⊥`)**: For the zero subspace `U = ⊥`, the sole vector in `U` is `0`,
the orthogonal projection `P_⊥ v` is `0`, and `‖v - P_⊥ v‖ = ‖v - u‖` holds with equality. -/
theorem best_approx_boundary_bot (v u : V) (hu : u ∈ (⊥ : Submodule 𝕜 V)) :
    u = 0 ∧ (⊥ : Submodule 𝕜 V).starProjection v = 0 ∧
      ‖v - (⊥ : Submodule 𝕜 V).starProjection v‖ = ‖v - u‖ := by
  have hu0 : u = 0 := (Submodule.mem_bot 𝕜).mp hu
  have hproj0 : (⊥ : Submodule 𝕜 V).starProjection v = 0 := by
    have hmem : (⊥ : Submodule 𝕜 V).starProjection v ∈ (⊥ : Submodule 𝕜 V) :=
      Submodule.starProjection_apply_mem ⊥ v
    exact (Submodule.mem_bot 𝕜).mp hmem
  refine ⟨hu0, hproj0, ?_⟩
  rw [hproj0, hu0]

/-- **Pythagorean Decomposition**: For any finite-dimensional subspace `U` of `V`, `v ∈ V`, and
`u ∈ U`, the difference `v - u` decomposes orthogonally as `(v - P_U v) + (P_U v - u)`, yielding
`‖v - u‖ ^ 2 = ‖v - P_U v‖ ^ 2 + ‖P_U v - u‖ ^ 2`. -/
theorem best_approx_pythagorean (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U]
    (v u : V) (hu : u ∈ U) :
    ‖v - u‖ ^ 2 = ‖v - U.starProjection v‖ ^ 2 + ‖U.starProjection v - u‖ ^ 2 := by
  have hproj_mem : U.starProjection v ∈ U := Submodule.starProjection_apply_mem U v
  have hdiff_mem : U.starProjection v - u ∈ U := U.sub_mem hproj_mem hu
  have horth_mem : v - U.starProjection v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hinner : inner 𝕜 (v - U.starProjection v) (U.starProjection v - u) = 0 := by
    rw [inner_eq_zero_symm]
    exact horth_mem (U.starProjection v - u) hdiff_mem
  have hdecomp : v - u = (v - U.starProjection v) + (U.starProjection v - u) := by abel
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (v - U.starProjection v) (U.starProjection v - u) hinner
  rw [← hdecomp] at hpyth
  nlinarith

/-- **Best-Approximation Inequality**: For any finite-dimensional subspace `U` of `V`, `v ∈ V`,
and `u ∈ U`, `‖v - P_U v‖ ≤ ‖v - u‖`. -/
theorem best_approximation_ineq (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U]
    (v u : V) (hu : u ∈ U) :
    ‖v - U.starProjection v‖ ≤ ‖v - u‖ := by
  have hpyth := best_approx_pythagorean U v u hu
  have hsq : ‖v - U.starProjection v‖ ^ 2 ≤ ‖v - u‖ ^ 2 := by
    nlinarith [sq_nonneg ‖U.starProjection v - u‖]
  nlinarith [norm_nonneg (v - U.starProjection v), norm_nonneg (v - u)]

/-- **Uniqueness of the Minimizer**: Equality `‖v - P_U v‖ = ‖v - u‖` holds if and only if
`u = P_U v`. -/
theorem best_approximation_eq_iff (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U]
    (v u : V) (hu : u ∈ U) :
    ‖v - U.starProjection v‖ = ‖v - u‖ ↔ u = U.starProjection v := by
  constructor
  · intro heq
    have hpyth := best_approx_pythagorean U v u hu
    have hsq_eq : ‖v - U.starProjection v‖ ^ 2 = ‖v - u‖ ^ 2 := by rw [heq]
    have hzero_sq : ‖U.starProjection v - u‖ ^ 2 = 0 := by linarith
    have hzero_norm : ‖U.starProjection v - u‖ = 0 := sq_eq_zero_iff.mp hzero_sq
    have hzero : U.starProjection v - u = 0 := norm_eq_zero.mp hzero_norm
    exact (sub_eq_zero.mp hzero).symm
  · intro hu_eq
    rw [hu_eq]

/-- **Main Theorem (Best Approximation in a Finite-Dimensional Subspace)**: For any
finite-dimensional subspace `U` of an arbitrary (not necessarily finite-dimensional) inner product
space `V` over `ℝ` or `ℂ`, `v ∈ V`, and `u ∈ U`:
`‖v - P_U v‖ ≤ ‖v - u‖` and `‖v - P_U v‖ = ‖v - u‖ ↔ u = P_U v`. -/
theorem best_approximation_in_finite_dim_subspace (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U]
    (v u : V) (hu : u ∈ U) :
    ‖v - U.starProjection v‖ ≤ ‖v - u‖ ∧
      (‖v - U.starProjection v‖ = ‖v - u‖ ↔ u = U.starProjection v) :=
  ⟨best_approximation_ineq U v u hu, best_approximation_eq_iff U v u hu⟩

end Main

section NonVacuity

/-- Explicit non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `U = span {e₀}`,
`v = (2, 3)`, and `u = (5, 0)`: `U` is a proper nontrivial finite-dimensional subspace, `u ∈ U`,
`P_U v = (2, 0)`, and the best-approximation inequality is strict (`‖v - P_U v‖ < ‖v - u‖`). -/
theorem non_vacuity_witness :
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (v u : EuclideanSpace ℝ (Fin 2)),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ u ∈ U ∧
      ‖v - U.starProjection v‖ < ‖v - u‖ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e0}
  let v : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e0 + (3 : ℝ) • e1
  let u : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • e0
  have hu : u ∈ U := Submodule.smul_mem U 5 (Submodule.subset_span (Set.mem_singleton e0))
  have hproj : U.starProjection v = (2 : ℝ) • e0 := by
    have hmem : (2 : ℝ) • e0 ∈ U :=
      Submodule.smul_mem U 2 (Submodule.subset_span (Set.mem_singleton e0))
    have hdiff_orth : (3 : ℝ) • e1 ∈ Uᗮ := by
      intro w hw
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      simp [e0, e1, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]
    have h1 : U.starProjection ((2 : ℝ) • e0) = (2 : ℝ) • e0 :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    have h2 : U.starProjection ((3 : ℝ) • e1) = 0 := by
      have hp_mem : U.starProjection ((3 : ℝ) • e1) ∈ U := Submodule.starProjection_apply_mem U _
      have horth : (3 : ℝ) • e1 - U.starProjection ((3 : ℝ) • e1) ∈ Uᗮ :=
        Submodule.sub_starProjection_mem_orthogonal _
      have hp_orth : U.starProjection ((3 : ℝ) • e1) ∈ Uᗮ := by
        have : U.starProjection ((3 : ℝ) • e1) =
            (3 : ℝ) • e1 - ((3 : ℝ) • e1 - U.starProjection ((3 : ℝ) • e1)) := by abel
        rw [this]
        exact Uᗮ.sub_mem hdiff_orth horth
      exact inner_self_eq_zero.mp (hp_orth _ hp_mem)
    rw [show v = (2 : ℝ) • e0 + (3 : ℝ) • e1 from rfl, map_add, h1, h2, add_zero]
  refine ⟨U, v, u, ?_, ?_, hu, ?_⟩
  · intro hbot
    have he0 : e0 ∈ U := Submodule.subset_span (Set.mem_singleton e0)
    rw [hbot, Submodule.mem_bot] at he0
    have h0 : e0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun x => x 0) he0
    simp [e0] at h0
  · intro htop
    have he1 : e1 ∈ U := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp he1 with ⟨c, hc⟩
    have h1 : (c • e0) 1 = e1 1 := congrArg (fun x => x 1) hc
    simp [e0, e1] at h1
  · have hle := best_approximation_ineq U v u hu
    have hne : u ≠ U.starProjection v := by
      rw [hproj]
      intro h
      have h0 : u 0 = ((2 : ℝ) • e0) 0 := congrArg (fun x => x 0) h
      simp [u, e0] at h0
    have hne_norm : ‖v - U.starProjection v‖ ≠ ‖v - u‖ := by
      intro heq
      exact hne ((best_approximation_eq_iff U v u hu).mp heq)
    exact lt_of_le_of_ne hle hne_norm

end NonVacuity

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace
