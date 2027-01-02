-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.VanishingOnLinearlyDependentLists
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Alternating Multilinear Forms and Determinants
# Target: Theorem: Triviality of Alternating Multilinear Forms Above Ambient Dimension
# Markdown Proof:
  [[Proof of Triviality of Alternating Multilinear Forms Above Ambient Dimension]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ`. The hypothesis `Nontrivial V` (i.e. `dim V ≥ 1`)
  and `0 < m` are not needed for the proof itself (it holds for `dim V = 0` as well).
  The space of alternating `m`-linear forms is `AlternatingMap F V F (Fin m)`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Let `F` be a field, `V` a finite-dimensional vector space over `F`, and `m : ℕ` with
`Module.finrank F V < m`. Then every alternating `m`-linear form on `V` is zero,
and the space of alternating `m`-linear forms has `finrank` equal to `0`.
-/
theorem triviality_above_ambient_dimension
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {m : ℕ}
    (h_gt : Module.finrank F V < m)
    (α : AlternatingMap F V F (Fin m)) :
    α = 0 := by
  ext v
  have h_dep : ¬ LinearIndependent F v := by
    intro h_li
    have h_le : Fintype.card (Fin m) ≤ Module.finrank F V :=
      LinearIndependent.fintype_card_le_finrank h_li
    simp only [Fintype.card_fin] at h_le
    omega
  exact vanishing_on_linearly_dependent_lists α v h_dep

/--
Corollary: under the same hypotheses `Module.finrank F V < m`, the vector space of
alternating `m`-linear forms on `V` has dimension `0`.
-/
theorem finrank_alternating_eq_zero_of_finrank_lt
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {m : ℕ}
    (h_gt : Module.finrank F V < m) :
    Module.finrank F (AlternatingMap F V F (Fin m)) = 0 := by
  have : Subsingleton (AlternatingMap F V F (Fin m)) :=
    subsingleton_of_forall_eq 0 (triviality_above_ambient_dimension h_gt)
  exact Module.finrank_zero_of_subsingleton

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `triviality_above_ambient_dimension` are jointly
satisfiable with `V = ℝ × ℝ` (`dim V = 2 ≥ 1`) and `m = 3 > 2`, and that the zero
`3`-linear form lies in `AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 3)` with every element equal to `0`.
-/
lemma triviality_above_ambient_dimension_witness :
    Module.finrank ℝ (ℝ × ℝ) < 3 ∧
      (∀ α : AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 3), α = 0) ∧
      Module.finrank ℝ (AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 3)) = 0 := by
  have h_gt : Module.finrank ℝ (ℝ × ℝ) < 3 := by
    simp only [Module.finrank_prod, Module.finrank_self]
    norm_num
  exact ⟨h_gt, triviality_above_ambient_dimension h_gt,
    finrank_alternating_eq_zero_of_finrank_lt h_gt⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 7: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.triviality_above_ambient_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triviality_above_ambient_dimension

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.finrank_alternating_eq_zero_of_finrank_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_alternating_eq_zero_of_finrank_lt
end AxiomAudit
