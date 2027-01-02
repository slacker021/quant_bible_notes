-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Proposition: Determinant Representation of the Complex Characteristic Polynomial
# Markdown Proof:
  [[Proof of Determinant Representation of the Complex Characteristic Polynomial]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The complex vector space `V` is a finite-dimensional `ℂ`-module `[FiniteDimensional ℂ V]`,
  with `T : V →ₗ[ℂ] V`. The distinct eigenvalues and their algebraic multiplicities are
  captured by the distinct roots `T.charpoly.roots.toFinset` of the characteristic polynomial
  and their multiplicities `T.charpoly.rootMultiplicity μ`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`,
  `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open Polynomial

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Let `V` be a finite-dimensional complex vector space and `T : V →ₗ[ℂ] V` a complex-linear
operator on `V`. Then for every `z : ℂ`,
`LinearMap.det (z • LinearMap.id - T) =`
`∏ μ ∈ T.charpoly.roots.toFinset, (z - μ) ^ T.charpoly.rootMultiplicity μ`.
-/
theorem determinant_charpoly_complex
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (z : ℂ) :
    LinearMap.det (z • LinearMap.id - T) =
      ∏ μ ∈ T.charpoly.roots.toFinset, (z - μ) ^ T.charpoly.rootMultiplicity μ := by
  -- Step 1: Identify `det (z • id - T)` with `T.charpoly.eval z` via a basis matrix representation.
  let b := Module.finBasis ℂ V
  have hdet : LinearMap.det (z • LinearMap.id - T) = T.charpoly.eval z := by
    rw [← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_id]
    rw [← LinearMap.charpoly_toMatrix T b, Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
  rw [hdet]
  -- Step 2: Because `ℂ` is algebraically closed, `T.charpoly` splits into linear factors.
  have hsplits : T.charpoly.Splits := IsAlgClosed.splits T.charpoly
  have hmonic : T.charpoly.Monic := LinearMap.charpoly_monic T
  have hprod : T.charpoly = (T.charpoly.roots.map (fun a => X - C a)).prod := by
    have := hsplits.eq_prod_roots
    rw [hmonic.leadingCoeff, C_1, one_mul] at this
    exact this
  conv_lhs => rw [hprod]
  -- Step 3: Evaluate the product at `z` and group equal roots by multiplicity.
  rw [eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_congr rfl ?_
  intro μ _
  rw [Polynomial.count_roots]

/--
Boundary case `finrank ℂ V = 0`: `LinearMap.det (z • LinearMap.id - T) = 1` for all `z : ℂ`.
-/
theorem determinant_charpoly_complex_zero_dim
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hdim : Module.finrank ℂ V = 0)
    (T : V →ₗ[ℂ] V)
    (z : ℂ) :
    LinearMap.det (z • LinearMap.id - T) = 1 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hdim
  have heq : z • LinearMap.id - T = LinearMap.id := by
    ext v
    exact Subsingleton.elim _ _
  rw [heq, LinearMap.det_id]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies the non-vacuity witness `V = ℂ²` (`Fin 2 → ℂ`) with `T₀(z₁, z₂) = (2 z₁ + z₂, 2 z₂)`,
for which `det (z I - T₀) = (z - 2)²`.
-/
lemma determinant_charpoly_complex_witness (z : ℂ) :
    let T₀ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun v => ![2 * v 0 + v 1, 2 * v 1]
        map_add' := by
          intro x y; ext i; fin_cases i <;> simp <;> ring
        map_smul' := by
          intro c x; ext i; fin_cases i <;> simp <;> ring }
    LinearMap.det (z • LinearMap.id - T₀) = (z - 2) ^ 2 := by
  intro T₀
  let b := Pi.basisFun ℂ (Fin 2)
  rw [← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_two]
  simp [T₀, b]
  ring

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 7: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.determinant_charpoly_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms determinant_charpoly_complex
end AxiomAudit
