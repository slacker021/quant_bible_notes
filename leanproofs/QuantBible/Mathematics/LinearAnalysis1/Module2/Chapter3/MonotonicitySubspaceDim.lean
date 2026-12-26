import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 2: Finite-Dimensional Vector Spaces
# Chapter: Chapter 3
# Target: Theorem: Monotonicity of Subspace Dimension
# Markdown Proof: [[Proof of Monotonicity of Subspace Dimension]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, 2.38 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Lean formalization generalizes the scalar field from ℝ or ℂ to an arbitrary field `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

-- Zone 5: Primary Target Theorem
/--
Establishes that every subspace `U` of a finite-dimensional vector space `V` over a field `F`
satisfies `dim U ≤ dim V`.
-/
theorem monotonicity_of_subspace_dimension
    (F : Type*)
    (V : Type*)
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (U : Submodule F V) :
    Module.finrank F U ≤ Module.finrank F V := by
  -- Milestone 1: Confirm that the subspace U inherits finite-dimensionality from V.
  have _ : FiniteDimensional F U := inferInstance
  -- Milestone 2: Handle the boundary case where U is the zero subspace.
  by_cases h_bot : U = ⊥
  · subst h_bot
    have h_dim_bot : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot F V
    rw [h_dim_bot]
    exact Nat.zero_le (Module.finrank F V)
  -- Milestone 3: General case (U ≠ ⊥). Map a basis of U into V via the canonical inclusion.
  · let bU : Module.Basis (Fin (Module.finrank F U)) F U := Module.finBasis F U
    have h_li_V : LinearIndependent F (fun i => U.subtype (bU i)) :=
      bU.linearIndependent.map' U.subtype U.ker_subtype
    have h_le : Fintype.card (Fin (Module.finrank F U)) ≤ Module.finrank F V :=
      LinearIndependent.fintype_card_le_finrank h_li_V
    calc
      Module.finrank F U = Fintype.card (Fin (Module.finrank F U)) := (Fintype.card_fin _).symm
      _ ≤ Module.finrank F V := h_le

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `monotonicity_of_subspace_dimension` are jointly satisfiable
by the explicit non-degenerate witness `V = ℝ²` and `U = span {(1, 0)}`, which satisfies
`1 = dim U ≤ dim V = 2` with `U ≠ ⊥` and `U ≠ ⊤`.
-/
lemma monotonicity_of_subspace_dimension_witness :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ)),
      FiniteDimensional ℝ (Fin 2 → ℝ) ∧
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      Module.finrank ℝ U = 1 ∧
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      Module.finrank ℝ U ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
  let v : Fin 2 → ℝ := ![1, 0]
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : v 0 = 0 := congr_fun h 0
    simp [v] at h0
  let U : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {v}
  have h_fin : FiniteDimensional ℝ (Fin 2 → ℝ) := inferInstance
  have h_li : LinearIndependent ℝ (fun _ : Unit => v) :=
    linearIndependent_unique_iff.mpr hv_ne
  have h_dim_U : Module.finrank ℝ U = 1 := by
    have h_eq : U = Submodule.span ℝ (Set.range (fun _ : Unit => v)) := by
      simp [U]
    rw [h_eq]
    simpa using Module.finrank_eq_card_basis (Module.Basis.span h_li)
  have h_dim_V : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  have h_ne_bot : U ≠ ⊥ := by
    intro h
    rw [h] at h_dim_U
    simp [finrank_bot] at h_dim_U
  have h_ne_top : U ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at h_dim_U
    omega
  refine ⟨U, h_fin, h_ne_bot, h_ne_top, h_dim_U, h_dim_V, ?_⟩
  omega

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.monotonicity_of_subspace_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_of_subspace_dimension

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.monotonicity_of_subspace_dimension_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_of_subspace_dimension_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
