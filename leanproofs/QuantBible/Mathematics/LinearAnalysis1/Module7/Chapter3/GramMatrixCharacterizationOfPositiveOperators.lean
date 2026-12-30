-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 3 - Positive Operators
# Target: Theorem: Gram-Matrix Characterization of Positive Operators
# Markdown Proof: [[Proof of Gram-Matrix Characterization of Positive Operators.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 7C
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝔽]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝔽 V]`, and `[FiniteDimensional 𝔽 V]`.
  In Mathlib, `inner 𝔽 x y` is conjugate-linear in the first slot and linear in the second slot;
  both conventions yield the identical adjoint relation
  `inner 𝔽 (R.adjoint (R x)) y = inner 𝔽 (R x) (R y)`
  and the identical real-part non-negativity condition `0 ≤ RCLike.re (inner 𝔽 (T v) v)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that two linear operators whose matrix entries with respect to an orthonormal basis
coincide must be equal on the entire space.
-/
private lemma eq_of_inner_orthonormalBasis_eq
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝔽 V)
    (T S : V →ₗ[𝔽] V)
    (h_eq : ∀ j k : Fin n, ⟪T (e k), e j⟫_𝔽 = ⟪S (e k), e j⟫_𝔽) :
    T = S := by
  apply e.toBasis.ext
  intro k
  apply ext_inner_right 𝔽
  intro w
  rw [← e.sum_repr w]
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_smul_right]
  exact congrArg _ (h_eq j k)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Characterizes positive operators on a nonzero finite-dimensional inner product space over `ℝ` or
`ℂ` via the existence of Gram vectors matching the operator matrix entries in any orthonormal
basis.
-/
theorem gram_matrix_characterization_of_positive_operators
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝔽 V)
    (T : V →ₗ[𝔽] V)
    (h_n : 0 < n) :
    (T.IsSymmetric ∧ ∀ v : V, 0 ≤ RCLike.re ⟪T v, v⟫_𝔽) ↔
      ∃ v : Fin n → V, ∀ j k : Fin n, ⟪T (e k), e j⟫_𝔽 = ⟪v k, v j⟫_𝔽 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, h_n⟩⟩
  constructor
  · -- Forward direction: T positive implies existence of Gram vectors.
    intro ⟨h_symm, h_nonneg⟩
    have hn : Module.finrank 𝔽 V = n := by
      have h_card := Module.finrank_eq_card_basis e.toBasis
      simpa [Fintype.card_fin] using h_card
    let u : OrthonormalBasis (Fin n) 𝔽 V := h_symm.eigenvectorBasis hn
    let lam : Fin n → ℝ := h_symm.eigenvalues hn
    have h_lam_nonneg : ∀ i : Fin n, 0 ≤ lam i := by
      intro i
      have h_pos_i := h_nonneg (u i)
      have h_eig : T (u i) = (lam i : 𝔽) • u i := h_symm.apply_eigenvectorBasis hn i
      rw [h_eig, inner_smul_left, RCLike.conj_ofReal] at h_pos_i
      have h_norm : ⟪u i, u i⟫_𝔽 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]
        norm_num
      rw [h_norm, mul_one, RCLike.ofReal_re] at h_pos_i
      exact h_pos_i
    let v : Fin n → V := fun k =>
      ∑ i : Fin n, ((Real.sqrt (lam i) : 𝔽) * ⟪u i, e k⟫_𝔽) • u i
    refine ⟨v, ?_⟩
    intro j k
    have h_lhs : ⟪T (e k), e j⟫_𝔽 =
        ∑ i : Fin n, starRingEnd 𝔽 ⟪u i, e k⟫_𝔽 * (lam i : 𝔽) * ⟪u i, e j⟫_𝔽 := by
      conv_lhs => rw [← u.sum_repr (e k)]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, h_symm.apply_eigenvectorBasis hn i, smul_smul, inner_smul_left, map_mul,
        RCLike.conj_ofReal, u.repr_apply_apply]
    have h_rhs : ⟪v k, v j⟫_𝔽 =
        ∑ i : Fin n, starRingEnd 𝔽 ⟪u i, e k⟫_𝔽 * (lam i : 𝔽) * ⟪u i, e j⟫_𝔽 := by
      change ⟪∑ i : Fin n, ((Real.sqrt (lam i) : 𝔽) * ⟪u i, e k⟫_𝔽) • u i,
        ∑ i' : Fin n, ((Real.sqrt (lam i') : 𝔽) * ⟪u i', e j⟫_𝔽) • u i'⟫_𝔽 = _
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]
        have h_sq : ((Real.sqrt (lam i) : 𝔽) * (Real.sqrt (lam i) : 𝔽)) = (lam i : 𝔽) := by
          exact_mod_cast Real.mul_self_sqrt (h_lam_nonneg i)
        rw [map_mul, RCLike.conj_ofReal]
        norm_num
        calc
          (Real.sqrt (lam i) : 𝔽) * ⟪e k, u i⟫_𝔽 *
              ((Real.sqrt (lam i) : 𝔽) * ⟪u i, e j⟫_𝔽)
              = ⟪e k, u i⟫_𝔽 *
                ((Real.sqrt (lam i) : 𝔽) * (Real.sqrt (lam i) : 𝔽)) * ⟪u i, e j⟫_𝔽 := by ring
          _ = ⟪e k, u i⟫_𝔽 * (lam i : 𝔽) * ⟪u i, e j⟫_𝔽 := by rw [h_sq]
      · intro i' _ h_ne
        rw [inner_smul_left, inner_smul_right, u.orthonormal.2 (Ne.symm h_ne), mul_zero, mul_zero]
      · intro h_abs
        exact (h_abs (Finset.mem_univ i)).elim
    rw [h_lhs, h_rhs]
  · -- Reverse direction: existence of Gram vectors implies T is positive.
    intro ⟨v, h_gram⟩
    -- Milestone 1: Construct the unique linear operator R mapping e k to v k.
    let R : V →ₗ[𝔽] V := e.toBasis.constr 𝔽 v
    have h_R_apply : ∀ k : Fin n, R (e k) = v k := by
      intro k
      exact e.toBasis.constr_basis 𝔽 v k
    -- Milestone 2: Show T = R.adjoint ∘ₗ R by matching orthonormal basis entries.
    have h_entries : ∀ j k : Fin n, ⟪T (e k), e j⟫_𝔽 = ⟪(R.adjoint ∘ₗ R) (e k), e j⟫_𝔽 := by
      intro j k
      calc
        ⟪T (e k), e j⟫_𝔽 = ⟪v k, v j⟫_𝔽 := h_gram j k
        _ = ⟪R (e k), R (e j)⟫_𝔽 := by rw [h_R_apply k, h_R_apply j]
        _ = ⟪R.adjoint (R (e k)), e j⟫_𝔽 := by rw [LinearMap.adjoint_inner_left]
        _ = ⟪(R.adjoint ∘ₗ R) (e k), e j⟫_𝔽 := rfl
    have h_T_eq : T = R.adjoint ∘ₗ R :=
      eq_of_inner_orthonormalBasis_eq e T (R.adjoint ∘ₗ R) h_entries
    -- Milestone 3: Deduce symmetry and non-negativity of T = R.adjoint ∘ₗ R.
    constructor
    · intro x y
      rw [h_T_eq]
      change ⟪R.adjoint (R x), y⟫_𝔽 = ⟪x, R.adjoint (R y)⟫_𝔽
      rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    · intro x
      rw [h_T_eq]
      change 0 ≤ RCLike.re ⟪R.adjoint (R x), x⟫_𝔽
      rw [LinearMap.adjoint_inner_left]
      exact inner_self_nonneg

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `gram_matrix_characterization_of_positive_operators` are jointly
satisfiable by the identity operator on `EuclideanSpace ℝ (Fin 2)` with the standard orthonormal
basis.
-/
lemma gram_matrix_characterization_of_positive_operators_witness :
    ∃ (_e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      0 < (2 : ℕ) ∧
      T.IsSymmetric ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re ⟪T v, v⟫_ℝ) ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), T x ≠ 0) := by
  refine ⟨EuclideanSpace.basisFun (Fin 2) ℝ, LinearMap.id, by norm_num, ?_, ?_, ?_⟩
  · intro x y
    rfl
  · intro x
    exact inner_self_nonneg
  · refine ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0, ?_⟩
    intro h_zero
    have h_norm : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    have h_zero' : EuclideanSpace.basisFun (Fin 2) ℝ 0 = 0 := h_zero
    rw [h_zero', norm_zero] at h_norm
    norm_num at h_norm

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.gram_matrix_characterization_of_positive_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_matrix_characterization_of_positive_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.gram_matrix_characterization_of_positive_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_matrix_characterization_of_positive_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
