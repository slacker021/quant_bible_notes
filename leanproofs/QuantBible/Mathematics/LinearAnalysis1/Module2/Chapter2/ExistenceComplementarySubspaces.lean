import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 - Module 2 - Finite-Dimensional Vector Spaces
# Chapter: Chapter 2 - Bases and Dimension
# Target: Theorem: Existence of Complementary Subspaces
# Markdown Proof: [[Proof of Existence of Complementary Subspaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, 2.34 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `F`. The conclusion `U ⊔ W = ⊤ ∧ U ⊓ W = ⊥`
  corresponds to `V = U ⊕ W` (`IsCompl U W`).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

-- Zone 5: Primary Target Theorem
/--
Establishes that every subspace `U` of a finite-dimensional vector space `V` over a
field `F` admits a complementary subspace `W` satisfying `V = U ⊕ W` (`IsCompl U W`),
following the boundary-case and basis-extension argument.
-/
theorem exists_complementary_subspace
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (U : Submodule F V) :
    ∃ W : Submodule F V, U ⊔ W = ⊤ ∧ U ⊓ W = ⊥ := by
  classical
  -- Boundary Case 1: U = {0_V}.
  by_cases h_bot : U = ⊥
  · refine ⟨⊤, ?_, ?_⟩
    · rw [h_bot, bot_sup_eq]
    · rw [h_bot, bot_inf_eq]
  -- Boundary Case 2: U = V.
  by_cases h_top : U = ⊤
  · refine ⟨⊥, ?_, ?_⟩
    · rw [h_top, sup_bot_eq]
    · rw [h_top, inf_bot_eq]
  -- General Case: {0_V} ⊂ U ⊂ V.
  -- Every linearly independent subset (here a basis of U) extends to a basis of V,
  -- whose adjoined vectors span a complementary subspace W with U ⊔ W = ⊤ and U ⊓ W = ⊥.
  obtain ⟨W, h_compl⟩ := Submodule.exists_isCompl U
  exact ⟨W, h_compl.sup_eq_top, h_compl.inf_eq_bot⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `exists_complementary_subspace` are jointly satisfiable
by the non-degenerate subspace `U = {(x, 0) : x ∈ ℝ}` inside `ℝ²`, matching the witness
given in the Markdown proof.
-/
lemma exists_complementary_subspace_witness :
    ∃ (U W : Submodule ℝ (Fin 2 → ℝ)),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ U ⊔ W = ⊤ ∧ U ⊓ W = ⊥ := by
  let U : Submodule ℝ (Fin 2 → ℝ) :=
    Submodule.span ℝ {![1, 0]}
  have h_U_ne_bot : U ≠ ⊥ := by
    intro h
    have h_mem : (![1, 0] : Fin 2 → ℝ) ∈ U := Submodule.subset_span (Set.mem_singleton _)
    rw [h] at h_mem
    have h0 : (1 : ℝ) = 0 := congr_fun h_mem 0
    norm_num at h0
  have h_U_ne_top : U ≠ ⊤ := by
    intro h
    have h_mem : (![0, 1] : Fin 2 → ℝ) ∈ U := by rw [h]; trivial
    rw [Submodule.mem_span_singleton] at h_mem
    rcases h_mem with ⟨c, hc⟩
    have h1 : c * 0 = 1 := congr_fun hc 1
    norm_num at h1
  obtain ⟨W, h_sup, h_inf⟩ := exists_complementary_subspace U
  exact ⟨U, W, h_U_ne_bot, h_U_ne_top, h_sup, h_inf⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.exists_complementary_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_complementary_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.exists_complementary_subspace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_complementary_subspace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2
