-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 2 - The Spectral Theorem
# Target: Theorem: The Real Spectral Theorem
# Markdown Proof: [[Proof of The Real Spectral Theorem]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.29
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℝ V]`, `[FiniteDimensional ℝ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

-- Zone 5: Primary Target Theorem
/--
Establishes the Real Spectral Theorem for a linear operator `T` on a
finite-dimensional real inner product space `V`:
1. `T` is self-adjoint (symmetric) if and only if there exists an orthonormal
   basis of `V` with respect to which the matrix of `T` is diagonal
   (`A_{j, k} = 0` for all `j ≠ k`).
2. There exists an orthonormal basis of `V` with respect to which the matrix of
   `T` is diagonal if and only if there exists an orthonormal basis of `V`
   consisting of eigenvectors of `T`.
-/
theorem real_spectral_theorem
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) :
    (T.IsSymmetric ↔
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
        ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) ∧
    ((∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
        ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) ↔
      ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
        (μ : Fin (Module.finrank ℝ V) → ℝ),
        ∀ k, T (b k) = μ k • b k) := by
  -- Milestone 1: Equivalence between a diagonal matrix representation in an
  -- orthonormal basis and an orthonormal eigenbasis.
  have h_diag_iff_eigen :
      (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
        ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) ↔
      ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
        (μ : Fin (Module.finrank ℝ V) → ℝ),
        ∀ k, T (b k) = μ k • b k := by
    constructor
    · rintro ⟨b, h_diag⟩
      refine ⟨b, fun k => LinearMap.toMatrix b.toBasis b.toBasis T k k, ?_⟩
      intro k
      have h_sum := (b.toBasis.sum_repr (T (b k))).symm
      rw [h_sum, Finset.sum_eq_single k]
      · simp [LinearMap.toMatrix_apply]
      · intro j _ hj
        have h0 : (b.toBasis.repr (T (b k))) j = 0 := by
          simpa [LinearMap.toMatrix_apply] using h_diag j k hj
        simp [h0]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · rintro ⟨b, μ, h_eig⟩
      refine ⟨b, ?_⟩
      intro j k hj
      simp [LinearMap.toMatrix_apply, h_eig k, hj]
  -- Milestone 2: Self-adjointness implies existence of an orthonormal eigenbasis
  -- (and hence a diagonal matrix representation).
  have h_symm_to_diag :
      T.IsSymmetric →
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
        ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0 := by
    intro hT
    apply h_diag_iff_eigen.mpr
    refine ⟨hT.eigenvectorBasis rfl, fun k => (hT.eigenvalues rfl k : ℝ), ?_⟩
    intro k
    exact hT.apply_eigenvectorBasis rfl k
  -- Milestone 3: An orthonormal eigenbasis implies self-adjointness.
  have h_diag_to_symm :
      (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
        ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) →
      T.IsSymmetric := by
    intro h_diag
    obtain ⟨b, μ, h_eig⟩ := h_diag_iff_eigen.mp h_diag
    intro x y
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right, h_eig, RCLike.conj_to_real]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hjk : k = j
    · subst hjk
      ring
    · simp [b.orthonormal.2 hjk]
  exact ⟨⟨h_symm_to_diag, h_diag_to_symm⟩, h_diag_iff_eigen⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `real_spectral_theorem` are jointly satisfied
by a non-trivial self-adjoint operator on `ℝ²` (`T(x₁, x₂) = (x₁ + 2x₂, 2x₁ + x₂)`).
-/
lemma real_spectral_theorem_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      (∃ (x y : EuclideanSpace ℝ (Fin 2)), T x ≠ T y) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0 + 2 * x 1, 2 * x 0 + x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }
  refine ⟨T, ?_, ?_⟩
  · intro x y
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · refine ⟨WithLp.toLp 2 ![1, 0], 0, ?_⟩
    intro h_eq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h_eq
    simp [T] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.real_spectral_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_spectral_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.real_spectral_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_spectral_theorem_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
