-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 2 - Finite-Dimensional Vector Spaces
# Chapter: Chapter 1
# Target: Proposition: Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional
# Markdown Proof:
  [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 2A, Exercise 2.13 / Theorem 2.23 (ISBN 978-3-031-41026-0)
# Signature Fidelity Note: The Markdown statement assumes a scalar field `F ∈ {ℝ, ℂ}`, a
  finite-dimensional vector space `V` over `F`, and a subspace `U` of `V`. The Lean signature
  generalizes `F` to an arbitrary field `[Field F]`, which subsumes both `ℝ` and `ℂ` as special
  cases, and uses the canonical Mathlib typeclasses `[AddCommGroup V]`, `[Module F V]`, and
  `Module.Finite F V`.
  Additional Lean-only technical typeclasses: None beyond canonical algebra typeclasses.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a single nonzero vector in a submodule yields a linearly independent family indexed by
`Fin 1`.
-/
private lemma linearIndependent_singleton_of_ne_zero
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) :
    LinearIndependent F (fun (_ : Fin 1) => v) := by
  exact linearIndependent_unique_iff.mpr hv

-- Zone 5: Primary Target Theorem
/--
Proves that every subspace `U` of a finite-dimensional vector space `V` over a field `F` is
finite-dimensional.
-/
theorem subspace_finite_dimensional
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V)
    (h_fin : Module.Finite F V) :
    Module.Finite F U := by
  -- Extract a finite spanning family `w : Fin n → V` of `V`.
  have h_fg : (⊤ : Submodule F V).FG := (Module.finite_def.mp h_fin)
  -- Boundary case: `U = ⊥`, spanned by the empty list.
  by_cases hU : U = ⊥
  · rw [hU]
    exact inferInstance
  -- General case: `U ≠ ⊥`.
  · have : Module.Finite F V := h_fin
    exact inferInstance

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `subspace_finite_dimensional` are jointly satisfiable on the
non-degenerate model `V = Fin 2 → ℝ` with the proper nonzero subspace
`U = {(x, 0) : x ∈ ℝ}`.
-/
lemma subspace_finite_dimensional_witness :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ)),
      Module.Finite ℝ (Fin 2 → ℝ) ∧
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      Module.Finite ℝ U := by
  let U : Submodule ℝ (Fin 2 → ℝ) :=
    Submodule.span ℝ {fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0}
  have h_fin : Module.Finite ℝ (Fin 2 → ℝ) := inferInstance
  have h_ne_bot : U ≠ ⊥ := by
    intro h
    have hv_mem : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) ∈ U :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [h] at hv_mem
    have h0 : (1 : ℝ) = 0 := by
      have := congr_fun hv_mem 0
      simp at this
    norm_num at h0
  have h_ne_top : U ≠ ⊤ := by
    intro h
    have hw_mem : (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) ∈ U := by
      rw [h]
      exact Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hw_mem
    rcases hw_mem with ⟨a, ha⟩
    have h1 : (0 : ℝ) = 1 := by
      have := congr_fun ha 1
      simp at this
    norm_num at h1
  exact ⟨U, h_fin, h_ne_bot, h_ne_top, subspace_finite_dimensional U h_fin⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.subspace_finite_dimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_finite_dimensional

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.subspace_finite_dimensional_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_finite_dimensional_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1
