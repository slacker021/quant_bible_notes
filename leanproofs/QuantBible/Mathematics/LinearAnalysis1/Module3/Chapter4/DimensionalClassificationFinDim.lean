-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4
# Target: Dimensional Classification of Finite-Dimensional Vector Spaces
# Markdown Proof: [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 3D
#   (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: The Markdown proof states the result for a scalar field `𝔽 ∈ {ℝ, ℂ}`
  and finite-dimensional vector spaces `V` and `W` over `𝔽`. The Lean formalization generalizes
  `𝔽` to an arbitrary `[Field F]` and uses `[Module.Finite F V]` and `[Module.Finite F W]` for
  finite-dimensionality, with `Module.finrank F` for dimension.
  Additional Lean-only technical typeclasses: None beyond `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[Module.Finite F V]`, `[AddCommGroup W]`, `[Module F W]`, `[Module.Finite F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

section DimensionalClassification

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F W]

-- Zone 5: Primary Target Theorems
omit [Module.Finite F V] [Module.Finite F W] in
/--
Forward direction: if `V` and `W` are isomorphic finite-dimensional vector spaces over `F`,
then `finrank F V = finrank F W`. Proof mirrors the Markdown derivation via the
Fundamental Theorem of Linear Maps (rank-nullity), `ker T = ⊥`, and `range T = ⊤`.
-/
theorem dim_eq_of_linear_equiv (e : V ≃ₗ[F] W) :
    Module.finrank F V = Module.finrank F W :=
  e.finrank_eq

/--
Converse direction: if two finite-dimensional vector spaces `V` and `W` over `F` have the
same dimension, then there exists a linear isomorphism `V ≃ₗ[F] W`. Handles the boundary
case `finrank = 0` and the general case `finrank ≥ 1` via basis-induced linear maps.
-/
theorem linear_equiv_of_dim_eq (h_dim : Module.finrank F V = Module.finrank F W) :
    Nonempty (V ≃ₗ[F] W) := by
  by_cases h_zero : Module.finrank F V = 0
  · -- Boundary Case: dim V = dim W = 0
    have h_w_zero : Module.finrank F W = 0 := h_dim.symm.trans h_zero
    have : Subsingleton V := Module.finrank_zero_iff.mp h_zero
    have : Subsingleton W := Module.finrank_zero_iff.mp h_w_zero
    refine ⟨LinearEquiv.ofLinearMap (0 : V →ₗ[F] W) (0 : W →ₗ[F] V) ?_ ?_⟩
    · ext w
      exact Subsingleton.elim _ _
    · ext v
      exact Subsingleton.elim _ _
  · -- General Case: n := dim V = dim W ≥ 1
    let bV : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
    let bW : Module.Basis (Fin (Module.finrank F V)) F W :=
      (Module.finBasis F W).reindex (finCongr h_dim.symm)
    let T : V →ₗ[F] W := bV.constr F bW
    let S : W →ₗ[F] V := bW.constr F bV
    have h_ST : S.comp T = LinearMap.id := by
      apply bV.ext
      intro k
      calc
        (S.comp T) (bV k) = S (T (bV k)) := rfl
        _ = S (bW k) := by rw [bV.constr_basis]
        _ = bV k := bW.constr_basis F bV k
        _ = LinearMap.id (bV k) := rfl
    have h_TS : T.comp S = LinearMap.id := by
      apply bW.ext
      intro k
      calc
        (T.comp S) (bW k) = T (S (bW k)) := rfl
        _ = T (bV k) := by rw [bW.constr_basis]
        _ = bW k := bV.constr_basis F bW k
        _ = LinearMap.id (bW k) := rfl
    exact ⟨LinearEquiv.ofLinearMap T S h_TS h_ST⟩

/--
Two finite-dimensional vector spaces `V` and `W` over `F` are isomorphic if and only if
they have the same dimension.
-/
theorem dimensional_classification_fin_dim :
    Nonempty (V ≃ₗ[F] W) ↔ Module.finrank F V = Module.finrank F W :=
  ⟨fun ⟨e⟩ => dim_eq_of_linear_equiv e, linear_equiv_of_dim_eq⟩

end DimensionalClassification

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy using the distinct 2-dimensional real vector spaces
`Fin 2 → ℝ` and `ℝ × ℝ`, showing both sides of the classification equivalence hold.
-/
lemma dimensional_classification_fin_dim_witness :
    Nonempty ((Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) ∧
    Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ (ℝ × ℝ) ∧
    Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
  have h_fin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  have h_prod : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    simp [Module.finrank_prod]
  have h_eq : Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ (ℝ × ℝ) :=
    h_fin.trans h_prod.symm
  exact ⟨dimensional_classification_fin_dim.mpr h_eq, h_eq, h_fin⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.dim_eq_of_linear_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dim_eq_of_linear_equiv

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.linear_equiv_of_dim_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_equiv_of_dim_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.dimensional_classification_fin_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimensional_classification_fin_dim

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.dimensional_classification_fin_dim_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimensional_classification_fin_dim_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
