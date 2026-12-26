-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces / Chapter 1
# Target: Theorem: Length of Linearly Independent List is at Most Length of Spanning List
# Markdown Proof:
  [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 2.22
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: The Markdown statement specifies a scalar field in `{ℝ, ℂ}` and
  finite lists `u_1, ..., u_m` and `w_1, ..., w_n`. This formalization generalizes the scalar
  field to an arbitrary `Field 𝕜` and indexes the lists as `u : Fin m → V` and `w : Fin n → V`.
  Additional Lean-only technical typeclasses: `[Field 𝕜]`, `[AddCommGroup V]`, `[Module 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that in any vector space `V` over a field `𝕜`, the length `m` of a linearly
independent list `u : Fin m → V` is at most the length `n` of a spanning list `w : Fin n → V`.
-/
theorem independent_le_spanning
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {m n : ℕ}
    (u : Fin m → V)
    (w : Fin n → V)
    (h_indep : LinearIndependent 𝕜 u)
    (h_span : Submodule.span 𝕜 (Set.range w) = ⊤) :
    m ≤ n := by
  classical
  -- Milestone 1: Certify finite-dimensionality from the finite spanning list `w`.
  have h_fg : (⊤ : Submodule 𝕜 V).FG := by
    rw [← h_span]
    exact Submodule.fg_span (Set.finite_range w)
  have : Module.Finite 𝕜 V := Module.Finite.of_fg_top h_fg
  -- Milestone 2: Bound the length of the linearly independent list above by `finrank 𝕜 V`.
  have h_le_finrank : m ≤ Module.finrank 𝕜 V := by
    simpa [Fintype.card_fin] using LinearIndependent.fintype_card_le_finrank h_indep
  -- Milestone 3: Bound `finrank 𝕜 V` above by the length of the spanning list `w`.
  have h_finrank_le : Module.finrank 𝕜 V ≤ n := by
    have h_span_card :
        Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range w)) ≤ (Set.range w).toFinset.card :=
      finrank_span_le_card (Set.range w)
    have h_range_card : (Set.range w).toFinset.card ≤ n := by
      simpa [Set.toFinset_range, Fintype.card_fin] using
        (Finset.card_image_le (f := w) (s := Finset.univ))
    rw [h_span, finrank_top] at h_span_card
    exact h_span_card.trans h_range_card
  -- Milestone 4: Combine the two inequalities by transitivity.
  calc
    m ≤ Module.finrank 𝕜 V := h_le_finrank
    _ ≤ n := h_finrank_le

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `independent_le_spanning` are jointly satisfiable in `ℝ²`
with `u₁ = (1, 1)` (`m = 1`) and `w₁ = (1, 0)`, `w₂ = (0, 1)` (`n = 2`), establishing
non-vacuity and `m = 1 ≤ 2 = n`.
-/
lemma independent_le_spanning_witness :
    ∃ (u : Fin 1 → (Fin 2 → ℝ)) (w : Fin 2 → (Fin 2 → ℝ)),
      LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range w) = ⊤ ∧
      1 ≤ 2 ∧
      u 0 ≠ 0 ∧
      w 0 ≠ w 1 := by
  let u : Fin 1 → (Fin 2 → ℝ) := fun _ _ => 1
  let w : Fin 2 → (Fin 2 → ℝ) := fun i j => if i = j then 1 else 0
  refine ⟨u, w, ?_, ?_, by norm_num, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    fin_cases i
    have h0 := congr_fun hg 0
    simpa [u] using h0
  · refine top_unique ?_
    intro x _
    have hx : x = x 0 • w 0 + x 1 • w 1 := by
      ext i
      fin_cases i <;> simp [w]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · intro h
    have h0 := congr_fun h 0
    norm_num [u] at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num [w] at h0

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.independent_le_spanning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms independent_le_spanning

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.independent_le_spanning_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms independent_le_spanning_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1
