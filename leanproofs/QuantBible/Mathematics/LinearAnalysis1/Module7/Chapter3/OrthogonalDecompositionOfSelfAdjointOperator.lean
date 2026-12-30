-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 3 - Positive Operators
# Target: Theorem: Orthogonal Decomposition of a Self-Adjoint Operator into Positive Parts
# Markdown Proof: [[Proof of Orthogonal Decomposition of a Self-Adjoint Operator into
  Positive Parts]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7C
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`, which unify the real and
  complex finite-dimensional inner product space cases.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

open scoped InnerProductSpace BigOperators

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a linear operator diagonal with respect to an orthonormal basis with
nonnegative real eigenvalues is a positive operator.
-/
private lemma isPositive_of_orthonormalBasis_eigenvalues
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (μ : Fin n → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (P : V →ₗ[𝕜] V) (hP : ∀ j, P (e j) = (μ j : 𝕜) • e j) :
    P.IsPositive := by
  have h_apply : ∀ v : V, P v = ∑ j, (e.repr v j * (μ j : 𝕜)) • e j := by
    intro v
    conv_lhs => rw [← e.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hP j, smul_smul]
  have h_symm : P.IsSymmetric := by
    intro u v
    rw [h_apply u, h_apply v]
    calc
      ⟪∑ j, (e.repr u j * (μ j : 𝕜)) • e j, v⟫_𝕜
          = ∑ j, (starRingEnd 𝕜) (e.repr u j * (μ j : 𝕜)) * ⟪e j, v⟫_𝕜 := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_smul_left]
      _ = ∑ j, (starRingEnd 𝕜) (e.repr u j) * ((μ j : 𝕜) * ⟪e j, v⟫_𝕜) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, RCLike.conj_ofReal, mul_assoc]
      _ = ∑ j, ⟪u, e j⟫_𝕜 * (e.repr v j * (μ j : 𝕜)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h_conj : (starRingEnd 𝕜) (e.repr u j) = ⟪u, e j⟫_𝕜 := by
              rw [OrthonormalBasis.repr_apply_apply, inner_conj_symm]
            have h_eq : ⟪e j, v⟫_𝕜 = e.repr v j := by
              rw [OrthonormalBasis.repr_apply_apply]
            rw [h_conj, h_eq, mul_comm (μ j : 𝕜)]
      _ = ⟪u, ∑ j, (e.repr v j * (μ j : 𝕜)) • e j⟫_𝕜 := by
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_smul_right, mul_comm]
  have h_nonneg : ∀ v : V, 0 ≤ RCLike.re ⟪P v, v⟫_𝕜 := by
    intro v
    rw [h_apply v, sum_inner, map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [inner_smul_left, map_mul (starRingEnd 𝕜), RCLike.conj_ofReal]
    have h_inner : ⟪e j, v⟫_𝕜 = e.repr v j := by
      rw [OrthonormalBasis.repr_apply_apply]
    rw [h_inner]
    have h_term :
        (starRingEnd 𝕜) (e.repr v j) * (μ j : 𝕜) * e.repr v j =
          ((μ j * ‖e.repr v j‖ ^ 2 : ℝ) : 𝕜) := by
      have h_mul :
          (starRingEnd 𝕜) (e.repr v j) * e.repr v j = ((‖e.repr v j‖ ^ 2 : ℝ) : 𝕜) := by
        simpa [mul_comm] using RCLike.mul_conj (e.repr v j)
      calc
        (starRingEnd 𝕜) (e.repr v j) * (μ j : 𝕜) * e.repr v j
            = (μ j : 𝕜) * ((starRingEnd 𝕜) (e.repr v j) * e.repr v j) := by ring
        _ = (μ j : 𝕜) * ((‖e.repr v j‖ ^ 2 : ℝ) : 𝕜) := by rw [h_mul]
        _ = ((μ j * ‖e.repr v j‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
    rw [h_term, RCLike.ofReal_re]
    exact mul_nonneg (hμ j) (sq_nonneg _)
  exact ⟨h_symm, h_nonneg⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that every self-adjoint operator `T` on a finite-dimensional inner
product space decomposes as `T = A - B` for positive operators `A` and `B`
such that `A + B` is a positive square root of `T * T` and `A * B = B * A = 0`.
-/
theorem orthogonal_decomposition_of_self_adjoint_operator
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (hT : T.IsSymmetric) :
    ∃ A B : V →ₗ[𝕜] V,
      A.IsPositive ∧
      B.IsPositive ∧
      T = A - B ∧
      (A + B).IsPositive ∧
      (A + B) * (A + B) = T * T ∧
      A * B = 0 ∧
      B * A = 0 := by
  let e : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V := hT.eigenvectorBasis rfl
  let lam : Fin (Module.finrank 𝕜 V) → ℝ := hT.eigenvalues rfl
  let A : V →ₗ[𝕜] V := e.toBasis.constr 𝕜 (fun j => ((max (lam j) 0 : ℝ) : 𝕜) • e j)
  let B : V →ₗ[𝕜] V := e.toBasis.constr 𝕜 (fun j => ((max (-lam j) 0 : ℝ) : 𝕜) • e j)
  -- Milestone 1: Record the action of `T`, `A`, and `B` on the eigenbasis `e`.
  have hT_basis : ∀ j, T (e j) = (lam j : 𝕜) • e j := fun j => hT.apply_eigenvectorBasis rfl j
  have hA_basis : ∀ j, A (e j) = ((max (lam j) 0 : ℝ) : 𝕜) • e j := fun j => by
    simp [A]
  have hB_basis : ∀ j, B (e j) = ((max (-lam j) 0 : ℝ) : 𝕜) • e j := fun j => by
    simp [B]
  -- Milestone 2: Certify positivity of `A`, `B`, and `A + B`.
  have hA_pos : A.IsPositive :=
    isPositive_of_orthonormalBasis_eigenvalues e (fun j => max (lam j) 0)
      (fun j => le_max_right _ _) A hA_basis
  have hB_pos : B.IsPositive :=
    isPositive_of_orthonormalBasis_eigenvalues e (fun j => max (-lam j) 0)
      (fun j => le_max_right _ _) B hB_basis
  have hAB_sum_basis : ∀ j, (A + B) (e j) = ((|lam j| : ℝ) : 𝕜) • e j := by
    intro j
    have h_real : max (lam j) (0 : ℝ) + max (-lam j) (0 : ℝ) = |lam j| := by
      rcases le_or_gt 0 (lam j) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith), abs_of_neg h, zero_add]
    calc
      (A + B) (e j) = A (e j) + B (e j) := rfl
      _ = ((max (lam j) (0 : ℝ) : ℝ) : 𝕜) • e j + ((max (-lam j) (0 : ℝ) : ℝ) : 𝕜) • e j := by
        rw [hA_basis j, hB_basis j]
      _ = ((max (lam j) (0 : ℝ) + max (-lam j) (0 : ℝ) : ℝ) : 𝕜) • e j := by
        rw [← add_smul, ← RCLike.ofReal_add]
      _ = ((|lam j| : ℝ) : 𝕜) • e j := by rw [h_real]
  have hAB_sum_pos : (A + B).IsPositive :=
    isPositive_of_orthonormalBasis_eigenvalues e (fun j => |lam j|)
      (fun j => abs_nonneg _) (A + B) hAB_sum_basis
  -- Milestone 3: Verify `T = A - B`, `(A + B)^2 = T^2`, and orthogonality `AB = BA = 0`.
  have h_sub : T = A - B := by
    apply e.toBasis.ext
    intro j
    have h_real : max (lam j) (0 : ℝ) - max (-lam j) (0 : ℝ) = lam j := by
      rcases le_or_gt 0 (lam j) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith), zero_sub, neg_neg]
    simp only [LinearMap.sub_apply, OrthonormalBasis.coe_toBasis]
    rw [hT_basis j, hA_basis j, hB_basis j, ← sub_smul, ← RCLike.ofReal_sub, h_real]
  have h_sq : (A + B) * (A + B) = T * T := by
    apply e.toBasis.ext
    intro j
    have h_real : |lam j| * |lam j| = lam j * lam j := by
      rw [← sq, ← sq, sq_abs]
    simp only [Module.End.mul_apply, OrthonormalBasis.coe_toBasis]
    rw [hAB_sum_basis j, map_smul, hAB_sum_basis j, smul_smul, ← RCLike.ofReal_mul, h_real,
      RCLike.ofReal_mul, ← smul_smul, ← hT_basis j, ← map_smul, ← hT_basis j]
  have h_mul_zero : ∀ j, max (lam j) (0 : ℝ) * max (-lam j) (0 : ℝ) = 0 := by
    intro j
    rcases le_or_gt 0 (lam j) with h | h
    · rw [max_eq_right (by linarith : -lam j ≤ 0), mul_zero]
    · rw [max_eq_right (le_of_lt h), zero_mul]
  have h_AB : A * B = 0 := by
    apply e.toBasis.ext
    intro j
    simp only [Module.End.mul_apply, LinearMap.zero_apply, OrthonormalBasis.coe_toBasis]
    rw [hB_basis j, map_smul, hA_basis j, smul_smul, ← RCLike.ofReal_mul, mul_comm,
      h_mul_zero j, RCLike.ofReal_zero, zero_smul]
  have h_BA : B * A = 0 := by
    apply e.toBasis.ext
    intro j
    simp only [Module.End.mul_apply, LinearMap.zero_apply, OrthonormalBasis.coe_toBasis]
    rw [hA_basis j, map_smul, hB_basis j, smul_smul, ← RCLike.ofReal_mul,
      h_mul_zero j, RCLike.ofReal_zero, zero_smul]
  exact ⟨A, B, hA_pos, hB_pos, h_sub, hAB_sum_pos, h_sq, h_AB, h_BA⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of
`orthogonal_decomposition_of_self_adjoint_operator` are jointly satisfiable
by the nonzero self-adjoint operator `T(x₀, x₁) = (2x₀, -3x₁)` on `ℝ²`.
-/
lemma orthogonal_decomposition_of_self_adjoint_operator_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      T ≠ 0 := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![2 * x 0, -3 * x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp <;> ring }
  refine ⟨T, ?_, ?_⟩
  · intro x y
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  · intro h_zero
    have h_val := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) =>
      f ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]) 0) h_zero
    simp [T] at h_val

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.orthogonal_decomposition_of_self_adjoint_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonal_decomposition_of_self_adjoint_operator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.orthogonal_decomposition_of_self_adjoint_operator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonal_decomposition_of_self_adjoint_operator_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
