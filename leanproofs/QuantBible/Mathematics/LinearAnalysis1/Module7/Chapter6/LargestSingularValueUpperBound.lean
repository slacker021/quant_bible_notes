import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 6 (Consequences of Singular Value Decomposition)
# Target: Theorem: Largest Singular Value Upper Bound
# Markdown Proof: [[Proof of Largest Singular Value Upper Bound]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Ed., 2024, Chapter 7E
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  with the singular value decomposition given explicitly by orthonormal families `e` and `f`
  and singular values `s : Fin m → ℝ` bounded above by `s₁ ≥ 0`.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[NormedAddCommGroup W]`, `[InnerProductSpace 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open scoped BigOperators

-- Zone 5: Primary Target Theorem
/--
Establishes that for any linear map `T : V →ₗ[𝕜] W` between inner product spaces
admitting a singular value decomposition `T v = ∑ k, s k • ⟪e k, v⟫_𝕜 • f k` with
orthonormal families `e` in `V` and `f` in `W` and nonnegative singular values
bounded above by `s₁ ≥ 0`, one has `‖T v‖ ≤ s₁ * ‖v‖` for every `v : V`.
-/
theorem largest_singular_value_upper_bound
    {𝕜 V W : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (m : ℕ)
    (s : Fin m → ℝ)
    (s₁ : ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (h_s_nonneg : ∀ k : Fin m, 0 ≤ s k)
    (h_s₁_ge : ∀ k : Fin m, s k ≤ s₁)
    (h_s₁_nonneg : 0 ≤ s₁)
    (h_e : Orthonormal 𝕜 e)
    (h_f : Orthonormal 𝕜 f)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝕜) * inner 𝕜 (e k) v) • f k) :
    ∀ v : V, ‖T v‖ ≤ s₁ * ‖v‖ := by
  intro v
  -- Milestone 1: Apply the norm characterization of orthonormal lists (Pythagorean theorem).
  have h_norm_sq :
      ‖T v‖ ^ 2 = ∑ k : Fin m, (s k) ^ 2 * ‖inner 𝕜 (e k) v‖ ^ 2 := by
    rw [h_svd v]
    have h_ortho :
        ‖∑ k : Fin m, ((s k : 𝕜) * inner 𝕜 (e k) v) • f k‖ ^ 2 =
          ∑ k : Fin m, ‖(s k : 𝕜) * inner 𝕜 (e k) v‖ ^ 2 := by
      have h_pair :
          Pairwise fun i j : Fin m =>
            inner 𝕜 (((s i : 𝕜) * inner 𝕜 (e i) v) • f i)
              (((s j : 𝕜) * inner 𝕜 (e j) v) • f j) = 0 := by
        intro i j hij
        rw [inner_smul_left, inner_smul_right, h_f.2 hij, mul_zero, mul_zero]
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜)]
      rw [inner_sum]
      simp_rw [sum_inner]
      have h_diag :
          ∀ i : Fin m,
            ∑ j : Fin m,
              inner 𝕜 (((s j : 𝕜) * inner 𝕜 (e j) v) • f j)
                (((s i : 𝕜) * inner 𝕜 (e i) v) • f i) =
            inner 𝕜 (((s i : 𝕜) * inner 𝕜 (e i) v) • f i)
              (((s i : 𝕜) * inner 𝕜 (e i) v) • f i) := by
        intro i
        refine Finset.sum_eq_single i ?_ (fun hi => (hi (Finset.mem_univ i)).elim)
        intro j _ hji
        exact h_pair hji
      simp_rw [h_diag]
      rw [map_sum]
      simp_rw [← norm_sq_eq_re_inner (𝕜 := 𝕜), norm_smul, h_f.1, mul_one]
    rw [h_ortho]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (h_s_nonneg k)]
    ring
  -- Milestone 2: Bound each `s k ^ 2` by `s₁ ^ 2`.
  have h_bound_sum :
      ∑ k : Fin m, (s k) ^ 2 * ‖inner 𝕜 (e k) v‖ ^ 2 ≤
        s₁ ^ 2 * ∑ k : Fin m, ‖inner 𝕜 (e k) v‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro k _
    have h_sq_le : (s k) ^ 2 ≤ s₁ ^ 2 := by
      nlinarith [h_s_nonneg k, h_s₁_ge k]
    have h_inner_nonneg : 0 ≤ ‖inner 𝕜 (e k) v‖ ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right h_sq_le h_inner_nonneg
  -- Milestone 3: Apply Bessel's inequality to the orthonormal family `e`.
  have h_bessel :
      ∑ k : Fin m, ‖inner 𝕜 (e k) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    exact h_e.sum_inner_products_le v
  -- Milestone 4: Combine the squared norm inequalities.
  have h_sq : ‖T v‖ ^ 2 ≤ (s₁ * ‖v‖) ^ 2 := by
    calc
      ‖T v‖ ^ 2
          = ∑ k : Fin m, (s k) ^ 2 * ‖inner 𝕜 (e k) v‖ ^ 2 := h_norm_sq
      _ ≤ s₁ ^ 2 * ∑ k : Fin m, ‖inner 𝕜 (e k) v‖ ^ 2 := h_bound_sum
      _ ≤ s₁ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left h_bessel (sq_nonneg s₁)
      _ = (s₁ * ‖v‖) ^ 2 := by ring
  -- Milestone 5: Take nonnegative square roots of both sides.
  have h_rhs_nonneg : 0 ≤ s₁ * ‖v‖ := mul_nonneg h_s₁_nonneg (norm_nonneg v)
  nlinarith [norm_nonneg (T v), h_rhs_nonneg, h_sq]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `largest_singular_value_upper_bound` are jointly
satisfiable by the non-zero diagonal map `T(x₁, x₂) = (3x₁, 2x₂)` on `ℝ²` with
singular values `s₁ = 3` and `s₂ = 2`.
-/
lemma largest_singular_value_upper_bound_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Fin 2 → ℝ) (s₁ : ℝ)
      (e : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      (∀ k : Fin 2, 0 ≤ s k) ∧
      (∀ k : Fin 2, s k ≤ s₁) ∧
      0 ≤ s₁ ∧
      Orthonormal ℝ e ∧
      Orthonormal ℝ f ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        T v = ∑ k : Fin 2, ((s k : ℝ) * inner ℝ (e k) v) • f k) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let s : Fin 2 → ℝ := ![3, 2]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => ∑ k : Fin 2, (s k * inner ℝ (b k) v) • b k
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [inner_smul_right, smul_smul]
        ring_nf }
  have h_ne : T ≠ 0 := by
    intro h_zero
    have h_app : T (b 0) = 0 := by rw [h_zero]; rfl
    have h_eval : T (b 0) = (3 : ℝ) • b 0 := by
      simp [T, Fin.sum_univ_two, s, b.orthonormal.1]
    rw [h_eval] at h_app
    have h_norm := congrArg norm h_app
    simp [norm_smul, b.orthonormal.1] at h_norm
  refine ⟨T, s, 3, b, b, h_ne, ?_, ?_, by norm_num, b.orthonormal, b.orthonormal, fun _ => rfl⟩
  · intro k; fin_cases k <;> norm_num [s]
  · intro k; fin_cases k <;> norm_num [s]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.largest_singular_value_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms largest_singular_value_upper_bound

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.largest_singular_value_upper_bound_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms largest_singular_value_upper_bound_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
