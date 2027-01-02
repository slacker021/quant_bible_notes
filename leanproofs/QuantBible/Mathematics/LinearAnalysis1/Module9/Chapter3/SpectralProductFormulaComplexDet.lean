-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# Target: Proposition: Spectral Product Formula for Complex Operator Determinants
# Markdown Proof:
  [[Proof of Spectral Product Formula for Complex Operator Determinants]]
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
operator on `V`. Then
`LinearMap.det T = ∏ μ ∈ T.charpoly.roots.toFinset, μ ^ T.charpoly.rootMultiplicity μ`.
-/
theorem spectral_product_formula_complex_det
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    LinearMap.det T =
      ∏ μ ∈ T.charpoly.roots.toFinset, μ ^ T.charpoly.rootMultiplicity μ := by
  let b := Module.finBasis ℂ V
  let n := Module.finrank ℂ V
  -- Step 1: Relate `det (-T)` to `T.charpoly.eval 0` via the matrix representation in basis `b`.
  have hdet0 : LinearMap.det (-T) = T.charpoly.eval 0 := by
    rw [← LinearMap.det_toMatrix b, map_neg]
    rw [← LinearMap.charpoly_toMatrix T b, Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
  -- Step 2: Factor `T.charpoly` over the algebraically closed field `ℂ` and evaluate at `0`.
  have hsplits : T.charpoly.Splits := IsAlgClosed.splits T.charpoly
  have hmonic : T.charpoly.Monic := LinearMap.charpoly_monic T
  have hprod : T.charpoly = (T.charpoly.roots.map (fun a => X - C a)).prod := by
    have := hsplits.eq_prod_roots
    rw [hmonic.leadingCoeff, C_1, one_mul] at this
    exact this
  have heval0 :
      T.charpoly.eval 0 =
        ∏ μ ∈ T.charpoly.roots.toFinset, (-μ) ^ T.charpoly.rootMultiplicity μ := by
    conv_lhs => rw [hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, eval_sub, eval_X, eval_C, zero_sub]
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl ?_
    intro μ _
    rw [Polynomial.count_roots]
  -- Step 3: Pull out the common sign factor `(-1)^n` from both sides.
  have hlhs : LinearMap.det (-T) = (-1 : ℂ) ^ n * LinearMap.det T := by
    have hsmul : -T = (-1 : ℂ) • T := by
      ext v
      simp
    rw [hsmul, LinearMap.det_smul]
  have hsum :
      ∑ μ ∈ T.charpoly.roots.toFinset, T.charpoly.rootMultiplicity μ = n := by
    have hcard :
        T.charpoly.roots.card =
          ∑ μ ∈ T.charpoly.roots.toFinset, T.charpoly.rootMultiplicity μ := by
      rw [← Multiset.toFinset_sum_count_eq T.charpoly.roots]
      refine Finset.sum_congr rfl ?_
      intro μ _
      rw [Polynomial.count_roots]
    rw [← hcard, ← hsplits.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  have hrhs :
      (∏ μ ∈ T.charpoly.roots.toFinset, (-μ) ^ T.charpoly.rootMultiplicity μ) =
        (-1 : ℂ) ^ n *
          ∏ μ ∈ T.charpoly.roots.toFinset, μ ^ T.charpoly.rootMultiplicity μ := by
    have hterm :
        ∀ μ ∈ T.charpoly.roots.toFinset,
          (-μ) ^ T.charpoly.rootMultiplicity μ =
            (-1 : ℂ) ^ T.charpoly.rootMultiplicity μ * μ ^ T.charpoly.rootMultiplicity μ := by
      intro μ _
      rw [← mul_pow, neg_one_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  -- Step 4: Cancel the nonzero sign factor `(-1)^n`.
  have hsign_ne : (-1 : ℂ) ^ n ≠ 0 := by
    exact pow_ne_zero n (by norm_num)
  have hcombined :
      (-1 : ℂ) ^ n * LinearMap.det T =
        (-1 : ℂ) ^ n *
          ∏ μ ∈ T.charpoly.roots.toFinset, μ ^ T.charpoly.rootMultiplicity μ := by
    calc (-1 : ℂ) ^ n * LinearMap.det T
        = LinearMap.det (-T) := hlhs.symm
      _ = T.charpoly.eval 0 := hdet0
      _ = ∏ μ ∈ T.charpoly.roots.toFinset, (-μ) ^ T.charpoly.rootMultiplicity μ := heval0
      _ = (-1 : ℂ) ^ n *
            ∏ μ ∈ T.charpoly.roots.toFinset, μ ^ T.charpoly.rootMultiplicity μ := hrhs
  exact mul_left_cancel₀ hsign_ne hcombined

/--
Boundary case `finrank ℂ V = 0`: `LinearMap.det T = 1`.
-/
theorem spectral_product_formula_complex_det_zero_dim
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hdim : Module.finrank ℂ V = 0)
    (T : V →ₗ[ℂ] V) :
    LinearMap.det T = 1 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hdim
  have heq : T = LinearMap.id := by
    ext v
    exact Subsingleton.elim _ _
  rw [heq, LinearMap.det_id]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies the non-vacuity witness `V = ℂ³` (`Fin 3 → ℂ`) with
`T₀(z₁, z₂, z₃) = (2 z₁ + z₂, 2 z₂, 5 z₃)`, whose determinant is `2^2 * 5^1 = 20`.
-/
lemma spectral_product_formula_complex_det_witness :
    let T₀ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun v => ![2 * v 0 + v 1, 2 * v 1, 5 * v 2]
        map_add' := by
          intro x y; ext i; fin_cases i <;> simp <;> ring
        map_smul' := by
          intro c x; ext i; fin_cases i <;> simp <;> ring }
    LinearMap.det T₀ = 2 ^ 2 * 5 ^ 1 := by
  intro T₀
  let b := Pi.basisFun ℂ (Fin 3)
  rw [← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_three]
  simp [T₀, b]
  norm_num

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 7: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.spectral_product_formula_complex_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_product_formula_complex_det
end AxiomAudit
