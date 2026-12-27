-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6 - Duality
# Target: Propositions 1 and 2: Coordinate Extraction and Dual-Basis Expansion
# Markdown Proof: [[Proof of Coordinate Extraction and Dual-Basis Expansion]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.111
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block over an arbitrary
  field `F` (generalizing `F ∈ {ℝ, ℂ}`).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

open BigOperators

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

section Proposition1

-- Zone 5: Primary Target Theorem (Coordinate Extraction)
/--
Extracts the unique coordinate of a vector with respect to a basis using a
dual functional family satisfying the Kronecker delta condition.
-/
theorem coordinate_extraction_coeff
    {n : ℕ}
    (b : Module.Basis (Fin n) F V)
    (φ : Fin n → (V →ₗ[F] F))
    (h_dual : ∀ j k : Fin n, φ j (b k) = if k = j then (1 : F) else 0)
    (v : V)
    (c : Fin n → F)
    (h_repr : v = ∑ k : Fin n, c k • b k)
    (j : Fin n) :
    φ j v = c j := by
  calc
    φ j v = φ j (∑ k : Fin n, c k • b k) := by rw [h_repr]
    _ = ∑ k : Fin n, c k * φ j (b k) := by
      simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ k : Fin n, c k * (if k = j then (1 : F) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [h_dual j k]
    _ = ∑ k : Fin n, if k = j then c k else 0 := by
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases h : k = j <;> simp [h]
    _ = c j := by simp

/--
Expands any vector in a finite-dimensional vector space as a linear combination
of basis vectors with coefficients given by the dual basis functionals.
Handles both the boundary case `n = 0` and the general case `n ≥ 1`.
-/
theorem coordinate_extraction_expansion
    {n : ℕ}
    (b : Module.Basis (Fin n) F V)
    (φ : Fin n → (V →ₗ[F] F))
    (h_dual : ∀ j k : Fin n, φ j (b k) = if k = j then (1 : F) else 0)
    (v : V) :
    v = ∑ j : Fin n, φ j v • b j := by
  -- Milestone 1: Obtain the canonical basis representation of `v`.
  have h_repr : v = ∑ k : Fin n, b.repr v k • b k := (b.sum_repr v).symm
  -- Milestone 2: Identify each coefficient via `coordinate_extraction_coeff`.
  have h_coeff : ∀ j : Fin n, φ j v = b.repr v j :=
    coordinate_extraction_coeff b φ h_dual v (fun k => b.repr v k) h_repr
  -- Milestone 3: Substitute the extracted coefficients back into the expansion.
  calc
    v = ∑ j : Fin n, b.repr v j • b j := h_repr
    _ = ∑ j : Fin n, φ j v • b j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [h_coeff j]

end Proposition1

section Proposition2

/--
Expands any linear functional on a finite-dimensional vector space as a linear
combination of the dual basis functionals with coefficients given by evaluation
on the primal basis.
-/
theorem dual_basis_expansion
    {n : ℕ}
    (b : Module.Basis (Fin n) F V)
    (φ : Fin n → (V →ₗ[F] F))
    (h_dual : ∀ j k : Fin n, φ j (b k) = if k = j then (1 : F) else 0)
    (ψ : V →ₗ[F] F) :
    ψ = ∑ j : Fin n, ψ (b j) • φ j := by
  ext v
  -- Milestone 1: Expand `v` in the basis using Proposition 1.
  have h_v : v = ∑ j : Fin n, φ j v • b j :=
    coordinate_extraction_expansion b φ h_dual v
  -- Milestone 2: Apply linearity of `ψ` and commutativity in `F`.
  calc
    ψ v = ψ (∑ j : Fin n, φ j v • b j) := by conv_lhs => rw [h_v]
    _ = ∑ j : Fin n, φ j v * ψ (b j) := by
      simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j : Fin n, ψ (b j) * φ j v := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact mul_comm _ _
    _ = (∑ j : Fin n, ψ (b j) • φ j) v := by
      simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of both Proposition 1 and Proposition 2 are
jointly satisfiable on `ℝ²` with the standard basis, coordinate projections,
a non-zero vector `v = (3, -2)`, and a non-zero functional `ψ(x) = 4x₀ + 5x₁`.
-/
lemma coordinate_extraction_dual_basis_witness :
    ∃ (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (φ : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
      (v : Fin 2 → ℝ)
      (ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      (∀ j k : Fin 2, φ j (b k) = if k = j then (1 : ℝ) else 0) ∧
      v ≠ 0 ∧
      ψ ≠ 0 := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let φ : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) := fun j => LinearMap.proj j
  let v : Fin 2 → ℝ := ![3, -2]
  let ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := (4 : ℝ) • LinearMap.proj 0 + (5 : ℝ) • LinearMap.proj 1
  refine ⟨b, φ, v, ψ, ?_, ?_, ?_⟩
  · intro j k
    simp [b, φ, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  · intro h_zero
    have h0 : v 0 = 0 := congrFun h_zero 0
    norm_num [v] at h0
  · intro h_zero
    have h0 : ψ (b 0) = 0 := by rw [h_zero]; rfl
    norm_num [ψ, b, Pi.basisFun_apply, Pi.single_apply] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.coordinate_extraction_coeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_extraction_coeff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.coordinate_extraction_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_extraction_expansion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_basis_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_basis_expansion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.coordinate_extraction_dual_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_extraction_dual_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
