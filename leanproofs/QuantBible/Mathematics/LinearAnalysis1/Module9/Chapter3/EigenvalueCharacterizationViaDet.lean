-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Theorem: Eigenvalue Characterization via the Determinant
# Markdown Proof:
  [[Proof of Eigenvalue Characterization via the Determinant]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ`. The finite-dimensional nonzero vector space `V`
  satisfies `Module.finrank F V = n` with `1 ≤ n`. The linear operator `T` is `T : V →ₗ[F] V`,
  and the scalar `λ` is `μ : F`. The eigenvalue predicate is `Module.End.HasEigenvalue T μ`,
  and the determinant is `LinearMap.det (μ • LinearMap.id - T)`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Let `F` be a field, `V` a finite-dimensional vector space over `F` with `n = finrank F V ≥ 1`,
`T : V →ₗ[F] V` a linear operator, and `μ : F` a scalar.
Then `μ` is an eigenvalue of `T` if and only if `LinearMap.det (μ • LinearMap.id - T) = 0`.
-/
theorem eigenvalue_characterization_via_det
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ}
    (_hn : 1 ≤ n)
    (_hdim : Module.finrank F V = n)
    (T : V →ₗ[F] V)
    (μ : F) :
    Module.End.HasEigenvalue T μ ↔ LinearMap.det (μ • LinearMap.id - T) = 0 := by
  -- Step 1: `μ` is an eigenvalue of `T` iff `T - μ • id` is not invertible.
  have h1 : Module.End.HasEigenvalue T μ ↔ ¬ IsUnit (T - μ • LinearMap.id) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    rw [spectrum.mem_iff]
    rw [show algebraMap F (Module.End F V) μ - T = -(T - μ • LinearMap.id) by
      ext v; simp [Algebra.algebraMap_eq_smul_one]]
    exact not_congr (IsUnit.neg_iff _)
  -- Step 2: `T - μ • id` is not invertible iff `μ • id - T` is not invertible.
  have h2 : ¬ IsUnit (T - μ • LinearMap.id) ↔ ¬ IsUnit (μ • LinearMap.id - T) := by
    rw [show μ • LinearMap.id - T = -(T - μ • LinearMap.id) by ext v; simp]
    exact (not_congr (IsUnit.neg_iff _)).symm
  -- Step 3: `μ • id - T` is not invertible iff `det (μ • id - T) = 0`.
  have h3 : ¬ IsUnit (μ • LinearMap.id - T) ↔ LinearMap.det (μ • LinearMap.id - T) = 0 := by
    rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  exact h1.trans (h2.trans h3)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `eigenvalue_characterization_via_det` are jointly satisfiable
by `V = ℝ × ℝ` (`n = 2`), `T(x₁, x₂) = (2 x₁, 3 x₂)`, and `μ = 2`.
-/
lemma eigenvalue_characterization_via_det_witness :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (μ : ℝ),
      1 ≤ 2 ∧
      Module.finrank ℝ (ℝ × ℝ) = 2 ∧
      Module.End.HasEigenvalue T μ ∧
      LinearMap.det (μ • LinearMap.id - T) = 0 := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (2 * x.1, 3 * x.2)
      map_add' := by intro x y; ext <;> simp [mul_add]
      map_smul' := by intro r x; ext <;> simp [mul_left_comm] }
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have heig : Module.End.HasEigenvalue T 2 := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (x := ((1 : ℝ), (0 : ℝ)))
    refine ⟨?_, by simp⟩
    rw [Module.End.mem_eigenspace_iff]
    ext <;> simp [T]
  have hdet : LinearMap.det ((2 : ℝ) • LinearMap.id - T) = 0 :=
    (eigenvalue_characterization_via_det (by norm_num) hdim T 2).mp heig
  exact ⟨T, 2, by norm_num, hdim, heig, hdet⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 7: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.eigenvalue_characterization_via_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_characterization_via_det
end AxiomAudit
