import Mathlib

/-!
# Proof of Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse

Formalization of
`Proof of Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse.md`.

Let `𝕜` be `ℝ` or `ℂ` (`RCLike 𝕜`), `V` a finite-dimensional inner product space over `𝕜`,
`W` an arbitrary inner product space over `𝕜`, `T : V →ₗ[𝕜] W`, `Tdag : W →ₗ[𝕜] V` its
pseudoinverse, and `b : W`.

Assuming the two algebraic properties of the pseudoinverse cited in the proof:
- Part (b): `∀ y : W, T (Tdag y) = ((LinearMap.range T).orthogonalProjectionOnto y : W)`
- Part (e): `LinearMap.range Tdag = (LinearMap.ker T)ᗮ`

we prove:
1. Boundary case `T = 0` and `Tdag = 0`.
2. Part (a) Least-squares minimization:
   `‖T (Tdag b) - b‖ ≤ ‖T x - b‖` for all `x : V`, with equality iff `x - Tdag b ∈ LinearMap.ker T`.
3. Part (b) Minimum-norm property:
   For all `x : V` with `x - Tdag b ∈ LinearMap.ker T`, `‖Tdag b‖ ≤ ‖x‖`, with equality iff
   `x = Tdag b`.
4. Explicit non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `T(x₀, x₁) = (x₀, 0)`,
   `Tdag = T`, and `b = (3, 4)`.
-/

noncomputable section

namespace QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse

section MainTheorems

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

omit [FiniteDimensional 𝕜 V] in
/-- Boundary case: if `T = 0` and `Tdag = 0`, then every `x : V` achieves equality in Part (a)
and satisfies `x - Tdag b ∈ ker T`, while `‖Tdag b‖ ≤ ‖x‖` with equality iff `x = Tdag b`. -/
theorem boundary_case_zero (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W)
    (hT : T = 0) (hTdag : Tdag = 0) (x : V) :
    ‖T (Tdag b) - b‖ = ‖T x - b‖ ∧
    x - Tdag b ∈ LinearMap.ker T ∧
    (‖Tdag b‖ ≤ ‖x‖ ∧ (‖Tdag b‖ = ‖x‖ ↔ x = Tdag b)) := by
  subst hT hTdag
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp [norm_nonneg]
  · simp [eq_comm]

/-- Helper: under `T T† = P_{range T}`, the residual `T (Tdag b) - b` lies in `(range T)ᗮ`. -/
private theorem residual_mem_orthogonal (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W)
    (h_TTdag : ∀ y : W, T (Tdag y) = ((LinearMap.range T).orthogonalProjectionOnto y : W)) :
    T (Tdag b) - b ∈ (LinearMap.range T)ᗮ := by
  intro u hu
  have hsub : b - ((LinearMap.range T).orthogonalProjectionOnto b : W) ∈ (LinearMap.range T)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal b
  have h2 : T (Tdag b) - b = -(b - ((LinearMap.range T).orthogonalProjectionOnto b : W)) := by
    rw [h_TTdag b]
    abel
  rw [h2, inner_neg_right, hsub u hu, neg_zero]

/-- Helper: Pythagorean decomposition of the residual norm squared (equation 3). -/
private theorem pythagorean_residual (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W) (x : V)
    (h_TTdag : ∀ y : W, T (Tdag y) = ((LinearMap.range T).orthogonalProjectionOnto y : W)) :
    ‖T x - b‖ ^ 2 = ‖T x - T (Tdag b)‖ ^ 2 + ‖T (Tdag b) - b‖ ^ 2 := by
  have hmem_range : T x - T (Tdag b) ∈ LinearMap.range T := by
    rw [← map_sub]
    exact ⟨x - Tdag b, rfl⟩
  have hmem_orth : T (Tdag b) - b ∈ (LinearMap.range T)ᗮ :=
    residual_mem_orthogonal T Tdag b h_TTdag
  have horth : inner 𝕜 (T x - T (Tdag b)) (T (Tdag b) - b) = 0 :=
    hmem_orth (T x - T (Tdag b)) hmem_range
  have hdecomp : T x - b = (T x - T (Tdag b)) + (T (Tdag b) - b) := by abel
  have hpyth : ‖(T x - T (Tdag b)) + (T (Tdag b) - b)‖ *
      ‖(T x - T (Tdag b)) + (T (Tdag b) - b)‖ =
      ‖T x - T (Tdag b)‖ * ‖T x - T (Tdag b)‖ +
      ‖T (Tdag b) - b‖ * ‖T (Tdag b) - b‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hdecomp, sq, sq, sq]
  exact hpyth

/-- Part (a), inequality: `‖T (Tdag b) - b‖ ≤ ‖T x - b‖` for all `x : V`. -/
theorem least_squares_norm_le (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W) (x : V)
    (h_TTdag : ∀ y : W, T (Tdag y) = ((LinearMap.range T).orthogonalProjectionOnto y : W)) :
    ‖T (Tdag b) - b‖ ≤ ‖T x - b‖ := by
  have hpyth := pythagorean_residual T Tdag b x h_TTdag
  have hsq : ‖T (Tdag b) - b‖ ^ 2 ≤ ‖T x - b‖ ^ 2 := by
    linarith [sq_nonneg ‖T x - T (Tdag b)‖]
  nlinarith [norm_nonneg (T (Tdag b) - b), norm_nonneg (T x - b)]

/-- Part (a), equality condition: `‖T (Tdag b) - b‖ = ‖T x - b‖ ↔ x - Tdag b ∈ ker T`. -/
theorem least_squares_eq_iff (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W) (x : V)
    (h_TTdag : ∀ y : W, T (Tdag y) = ((LinearMap.range T).orthogonalProjectionOnto y : W)) :
    ‖T (Tdag b) - b‖ = ‖T x - b‖ ↔ x - Tdag b ∈ LinearMap.ker T := by
  have hpyth := pythagorean_residual T Tdag b x h_TTdag
  constructor
  · intro heq
    have hsq_eq : ‖T x - b‖ ^ 2 = ‖T (Tdag b) - b‖ ^ 2 := by rw [heq]
    have hzero_sq : ‖T x - T (Tdag b)‖ ^ 2 = 0 := by linarith
    have hzero : T x - T (Tdag b) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)
    change T (x - Tdag b) = 0
    rw [map_sub]
    exact hzero
  · intro hker
    have hzero : T x - T (Tdag b) = 0 := by
      rw [← map_sub]
      exact hker
    have hsq_eq : ‖T x - b‖ ^ 2 = ‖T (Tdag b) - b‖ ^ 2 := by
      rw [hpyth, hzero, norm_zero]
      ring
    nlinarith [norm_nonneg (T (Tdag b) - b), norm_nonneg (T x - b)]

omit [FiniteDimensional 𝕜 V] in
/-- Helper: Pythagorean decomposition of `‖x‖²` for `x ∈ Tdag b + ker T` (equation 6). -/
private theorem pythagorean_min_norm (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W) (x : V)
    (h_range_Tdag : LinearMap.range Tdag = (LinearMap.ker T)ᗮ)
    (hx : x - Tdag b ∈ LinearMap.ker T) :
    ‖x‖ ^ 2 = ‖Tdag b‖ ^ 2 + ‖x - Tdag b‖ ^ 2 := by
  have hmem_orth : Tdag b ∈ (LinearMap.ker T)ᗮ := by
    rw [← h_range_Tdag]
    exact ⟨b, rfl⟩
  have horth : inner 𝕜 (Tdag b) (x - Tdag b) = 0 :=
    Submodule.inner_left_of_mem_orthogonal hx hmem_orth
  have hdecomp : x = Tdag b + (x - Tdag b) := by abel
  have hpyth : ‖Tdag b + (x - Tdag b)‖ * ‖Tdag b + (x - Tdag b)‖ =
      ‖Tdag b‖ * ‖Tdag b‖ + ‖x - Tdag b‖ * ‖x - Tdag b‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  calc
    ‖x‖ ^ 2 = ‖Tdag b + (x - Tdag b)‖ * ‖Tdag b + (x - Tdag b)‖ := by rw [← hdecomp, sq]
    _ = ‖Tdag b‖ * ‖Tdag b‖ + ‖x - Tdag b‖ * ‖x - Tdag b‖ := hpyth
    _ = ‖Tdag b‖ ^ 2 + ‖x - Tdag b‖ ^ 2 := by rw [sq, sq]

/-- Part (b), inequality: for all `x ∈ Tdag b + ker T`, `‖Tdag b‖ ≤ ‖x‖`. -/
theorem minimum_norm_le (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W) (x : V)
    (h_range_Tdag : LinearMap.range Tdag = (LinearMap.ker T)ᗮ)
    (hx : x - Tdag b ∈ LinearMap.ker T) :
    ‖Tdag b‖ ≤ ‖x‖ := by
  have hpyth := pythagorean_min_norm T Tdag b x h_range_Tdag hx
  have hsq : ‖Tdag b‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖x - Tdag b‖]
  nlinarith [norm_nonneg (Tdag b), norm_nonneg x]

/-- Part (b), equality condition: for all `x ∈ Tdag b + ker T`, `‖Tdag b‖ = ‖x‖ ↔ x = Tdag b`. -/
theorem minimum_norm_eq_iff (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W) (x : V)
    (h_range_Tdag : LinearMap.range Tdag = (LinearMap.ker T)ᗮ)
    (hx : x - Tdag b ∈ LinearMap.ker T) :
    ‖Tdag b‖ = ‖x‖ ↔ x = Tdag b := by
  have hpyth := pythagorean_min_norm T Tdag b x h_range_Tdag hx
  constructor
  · intro heq
    have hsq_eq : ‖x‖ ^ 2 = ‖Tdag b‖ ^ 2 := by rw [heq]
    have hzero_sq : ‖x - Tdag b‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq))
  · intro heq
    rw [heq]

/-- Combined theorem: Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse. -/
theorem optimal_least_squares_via_pseudoinverse (T : V →ₗ[𝕜] W) (Tdag : W →ₗ[𝕜] V) (b : W)
    (h_TTdag : ∀ y : W, T (Tdag y) = ((LinearMap.range T).orthogonalProjectionOnto y : W))
    (h_range_Tdag : LinearMap.range Tdag = (LinearMap.ker T)ᗮ) :
    (∀ x : V, ‖T (Tdag b) - b‖ ≤ ‖T x - b‖ ∧
      (‖T (Tdag b) - b‖ = ‖T x - b‖ ↔ x - Tdag b ∈ LinearMap.ker T)) ∧
    (∀ x : V, x - Tdag b ∈ LinearMap.ker T →
      ‖Tdag b‖ ≤ ‖x‖ ∧ (‖Tdag b‖ = ‖x‖ ↔ x = Tdag b)) :=
  ⟨fun x => ⟨least_squares_norm_le T Tdag b x h_TTdag, least_squares_eq_iff T Tdag b x h_TTdag⟩,
   fun x hx => ⟨minimum_norm_le T Tdag b x h_range_Tdag hx,
                minimum_norm_eq_iff T Tdag b x h_range_Tdag hx⟩⟩

end MainTheorems

section NonVacuityWitness

/-- Explicit non-vacuity witness on `ℝ²`: `T(x₀, x₁) = (x₀, 0)`, `Tdag = T`, and `b = (3, 4)`. -/
theorem witness_R2 :
    let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x => !₂[x 0, 0]
        map_add' := fun x y => by
          ext i
          fin_cases i
          · change (x.ofLp 0 + y.ofLp 0) = x.ofLp 0 + y.ofLp 0; rfl
          · change (0 : ℝ) = 0 + 0; ring
        map_smul' := fun c x => by
          ext i
          fin_cases i
          · change c * x.ofLp 0 = c * x.ofLp 0; rfl
          · change (0 : ℝ) = c * 0; ring }
    let b : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 4]
    T b = !₂[(3 : ℝ), 0] ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), ‖T (T b) - b‖ ≤ ‖T x - b‖ ∧
      (‖T (T b) - b‖ = ‖T x - b‖ ↔ x - T b ∈ LinearMap.ker T)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x - T b ∈ LinearMap.ker T →
      ‖T b‖ ≤ ‖x‖ ∧ (‖T b‖ = ‖x‖ ↔ x = T b)) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => !₂[x 0, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · change (x.ofLp 0 + y.ofLp 0) = x.ofLp 0 + y.ofLp 0; rfl
        · change (0 : ℝ) = 0 + 0; ring
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · change c * x.ofLp 0 = c * x.ofLp 0; rfl
        · change (0 : ℝ) = c * 0; ring }
  let b : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 4]
  have hTT : ∀ y : EuclideanSpace ℝ (Fin 2),
      T (T y) = ((LinearMap.range T).orthogonalProjectionOnto y : EuclideanSpace ℝ (Fin 2)) := by
    intro y
    have hmem : T (T y) ∈ LinearMap.range T := ⟨T y, rfl⟩
    have horth : ∀ z ∈ LinearMap.range T, inner ℝ (y - T (T y)) z = 0 := by
      rintro z ⟨w, rfl⟩
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change w.ofLp 0 * (y.ofLp 0 - y.ofLp 0) + (0 : ℝ) * (y.ofLp 1 - 0) = 0
      ring
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm
  have hrange : LinearMap.range T = (LinearMap.ker T)ᗮ := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ u hu
      have hu0 : u.ofLp 0 = 0 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hu
        simpa [T] using this
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change w.ofLp 0 * u.ofLp 0 + (0 : ℝ) * u.ofLp 1 = 0
      rw [hu0]; ring
    · intro hv
      refine ⟨v, ?_⟩
      have h01 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.ker T := by
        ext i
        fin_cases i <;> simp [T]
      have hv1 : v.ofLp 1 = 0 := by
        have h := hv !₂[(0 : ℝ), 1] h01
        rw [PiLp.inner_apply, Fin.sum_univ_two] at h
        change v.ofLp 0 * (0 : ℝ) + v.ofLp 1 * 1 = 0 at h
        linarith
      ext i
      fin_cases i <;> simp [T, hv1]
  have hmain := optimal_least_squares_via_pseudoinverse T T b hTT hrange
  refine ⟨?_, hmain.1, hmain.2⟩
  ext i
  fin_cases i <;> simp

end NonVacuityWitness

end QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse
