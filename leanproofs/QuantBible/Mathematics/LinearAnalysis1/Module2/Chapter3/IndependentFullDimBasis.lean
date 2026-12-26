-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 3 - Bases and Dimension
# Target: Theorem: A Linearly Independent List of Full Dimension is a Basis
# Markdown Proof: [[Proof that a Linearly Independent List of Full Dimension is a Basis]]
# Primary Source: Axler, S., *Linear Algebra Done Right*, 4th ed., 2024,
  Result 2.38 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `{ℝ, ℂ}` to an arbitrary field `F` in accordance with
  coordinate-free abstraction. A list of length `n = Module.finrank F V` is represented by
  its canonical Mathlib indexed family `v : Fin (Module.finrank F V) → V`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that every linearly independent family of vectors in a finite-dimensional
vector space whose length equals the dimension of the space spans the entire space and
therefore forms a basis.
-/
theorem independent_full_dim_is_basis
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (v : Fin (Module.finrank F V) → V)
    (h_indep : LinearIndependent F v) :
    ∃ B : Module.Basis (Fin (Module.finrank F V)) F V, ∀ i, B i = v i := by
  by_cases h_zero : Module.finrank F V = 0
  · -- Boundary Case (n = 0): The space is trivial, so the empty family spans `⊤`.
    have h_sub : Subsingleton V := Module.finrank_zero_iff.mp h_zero
    have h_span : ⊤ ≤ Submodule.span F (Set.range v) := by
      intro x _
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
      exact Submodule.zero_mem _
    exact ⟨Module.Basis.mk h_indep h_span, fun i => Module.Basis.mk_apply h_indep h_span i⟩
  · -- General Case (n ≥ 1): Extend `v` to a basis via cardinality equality.
    have h_pos : 0 < Module.finrank F V := Nat.pos_of_ne_zero h_zero
    have _ : 1 ≤ Module.finrank F V := h_pos
    have h_card : Fintype.card (Fin (Module.finrank F V)) = Module.finrank F V :=
      Fintype.card_fin (Module.finrank F V)
    have h_span : ⊤ ≤ Submodule.span F (Set.range v) := by
      have h_top : Submodule.span F (Set.range v) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card h_indep, h_card])
      rw [h_top]
    exact ⟨Module.Basis.mk h_indep h_span, fun i => Module.Basis.mk_apply h_indep h_span i⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `independent_full_dim_is_basis` are jointly satisfiable
by the explicit linearly independent pair `(1, 0), (1, 1)` in `ℝ²`.
-/
lemma independent_full_dim_is_basis_witness :
    ∃ (v : Fin 2 → (Fin 2 → ℝ)),
      LinearIndependent ℝ v ∧
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      v 0 ≠ v 1 ∧
      ∃ B : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ), ∀ i, B i = v i := by
  let v : Fin 2 → (Fin 2 → ℝ) := ![![1, 0], ![1, 1]]
  have h_finrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  have h_indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 + c 1 = 0 := by
      have := congrFun hc 0
      simpa [v, Fin.sum_univ_two] using this
    have h1 : c 1 = 0 := by
      have := congrFun hc 1
      simpa [v, Fin.sum_univ_two] using this
    fin_cases i
    · dsimp; linarith
    · exact h1
  have h_ne : v 0 ≠ v 1 := by
    intro h
    have := congrFun h 1
    norm_num [v] at this
  have h_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have h_top : Submodule.span ℝ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card h_indep, Fintype.card_fin, h_finrank])
    rw [h_top]
  exact ⟨v, h_indep, h_finrank, h_ne,
    ⟨Module.Basis.mk h_indep h_span, fun i => Module.Basis.mk_apply h_indep h_span i⟩⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.independent_full_dim_is_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms independent_full_dim_is_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.independent_full_dim_is_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms independent_full_dim_is_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
