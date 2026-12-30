-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Theorem: Reality of Eigenvalues of Self-Adjoint Operators
# Markdown Proof: [[Proof of Reality of Eigenvalues of Self-Adjoint Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.13
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
  Note that Mathlib's inner product is conjugate-linear in the first slot and linear in the
  second slot, whereas the Markdown proof uses linearity in the first slot and conjugate-linearity
  in the second slot; the algebraic derivation is adjusted accordingly with identical result.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open scoped InnerProductSpace

-- Zone 5: Primary Target Theorem
/--
Proves that every eigenvalue of a self-adjoint linear operator on a finite-dimensional
inner product space over `ℝ` or `ℂ` is equal to its complex conjugate (hence real).
-/
theorem reality_of_eigenvalues_of_self_adjoint_operators
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (lam : 𝕜)
    (v : V)
    (h_sa : T = LinearMap.adjoint T)
    (h_ne : v ≠ 0)
    (h_eig : T v = lam • v) :
    starRingEnd 𝕜 lam = lam := by
  -- Milestone 1: Compute the inner product identity via self-adjointness and eigenvalue equation.
  have h_chain : lam * ⟪v, v⟫_𝕜 = starRingEnd 𝕜 lam * ⟪v, v⟫_𝕜 := by
    calc
      lam * ⟪v, v⟫_𝕜 = ⟪v, lam • v⟫_𝕜 := by
        rw [inner_smul_right]
      _ = ⟪v, T v⟫_𝕜 := by
        rw [← h_eig]
      _ = ⟪v, LinearMap.adjoint T v⟫_𝕜 := by
        rw [← h_sa]
      _ = ⟪T v, v⟫_𝕜 := by
        exact LinearMap.adjoint_inner_right T v v
      _ = ⟪lam • v, v⟫_𝕜 := by
        rw [h_eig]
      _ = starRingEnd 𝕜 lam * ⟪v, v⟫_𝕜 := by
        rw [inner_smul_left]
  -- Milestone 2: Subtract to obtain `(lam - starRingEnd 𝕜 lam) * ⟪v, v⟫_𝕜 = 0`.
  have h_diff : (lam - starRingEnd 𝕜 lam) * ⟪v, v⟫_𝕜 = 0 := by
    calc
      (lam - starRingEnd 𝕜 lam) * ⟪v, v⟫_𝕜 = lam * ⟪v, v⟫_𝕜 - starRingEnd 𝕜 lam * ⟪v, v⟫_𝕜 := by
        ring
      _ = 0 := sub_eq_zero.mpr h_chain
  -- Milestone 3: Positive-definiteness gives `⟪v, v⟫_𝕜 ≠ 0`, forcing `starRingEnd 𝕜 lam = lam`.
  have h_inner_ne : ⟪v, v⟫_𝕜 ≠ 0 := by
    exact inner_self_ne_zero.mpr h_ne
  have h_sub_zero : lam - starRingEnd 𝕜 lam = 0 := by
    exact (mul_eq_zero.mp h_diff).resolve_right h_inner_ne
  exact (sub_eq_zero.mp h_sub_zero).symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `reality_of_eigenvalues_of_self_adjoint_operators` are jointly
satisfiable by a non-scalar self-adjoint operator on `ℂ²` with a nonzero eigenvector and distinct
real eigenvalues.
-/
lemma reality_of_eigenvalues_of_self_adjoint_operators_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (lam : ℂ)
      (v : EuclideanSpace ℂ (Fin 2)),
      T = LinearMap.adjoint T ∧
      v ≠ 0 ∧
      T v = lam • v ∧
      starRingEnd ℂ lam = lam := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![2 * z 0, 3 * z 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨T, 2, v, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [LinearMap.adjoint_inner_right]
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, map_ofNat]
    ring
  · intro hv
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0) hv
    simp [v] at h0
  · ext i
    fin_cases i <;> simp [T, v]
  · exact map_ofNat (starRingEnd ℂ) 2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.reality_of_eigenvalues_of_self_adjoint_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reality_of_eigenvalues_of_self_adjoint_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.reality_of_eigenvalues_of_self_adjoint_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reality_of_eigenvalues_of_self_adjoint_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
