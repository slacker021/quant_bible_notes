-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Volume: Linear Analysis 1 — Module 2: Finite-Dimensional Vector Spaces
# Chapter: Chapter 3
# Target: Theorem: A Spanning List of Full Dimension is a Basis
# Markdown Proof: [[Proof that a Spanning List of Full Dimension is a Basis]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 2.C,
  Theorem 2.42 (DOI: `10.1007/978-3-031-41026-0`)
# Signature Fidelity Note: Generalizes the scalar field `F ∈ {ℝ, ℂ}` to any `[Field F]`.
  Represents a spanning list of length `n = dim V` as a family
  `v : Fin (Module.finrank F V) → V` whose range spans `V`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

-- Zone 5: Primary Target Theorem
/--
Establishes that in a finite-dimensional vector space `V` over a field `F`,
any spanning family `v` indexed by `Fin (Module.finrank F V)` is linearly
independent and therefore forms a basis of `V`.
-/
theorem spanning_full_dim_is_basis
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (v : Fin (Module.finrank F V) → V)
    (h_span : Submodule.span F (Set.range v) = ⊤) :
    LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤ := by
  -- Milestone 1: Handle the boundary case where `dim V = 0`.
  by_cases h_zero : Module.finrank F V = 0
  · refine ⟨?_, h_span⟩
    rw [linearIndependent_iff']
    intro s g _ i _
    exact Fin.elim0 (h_zero ▸ i)
  -- Milestone 2: In the general case, extract a linearly independent spanning subfamily.
  · have h_li : LinearIndependent F v := by
      classical
      obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range v)
      have hs_top : Submodule.span F s = ⊤ := hs_span.trans h_span
      have h_fin : Set.Finite (Set.range v) := Set.finite_range v
      have hs_fin : s.Finite := h_fin.subset hs_sub
      have h_card_s : hs_fin.toFinset.card = Module.finrank F V := by
        let _ : Fintype s := hs_fin.fintype
        have := finrank_span_eq_card (R := F) hs_li
        rw [Subtype.range_coe, hs_top, finrank_top] at this
        simpa [Set.toFinset_card] using this.symm
      have h_card_range_le : h_fin.toFinset.card ≤ Module.finrank F V := by
        calc
          h_fin.toFinset.card = (Finset.univ.image v).card := by
            congr 1
            ext x
            simp
          _ ≤ (Finset.univ : Finset (Fin (Module.finrank F V))).card :=
            Finset.card_image_le
          _ = Module.finrank F V := by simp
      have h_sub_fin : hs_fin.toFinset ⊆ h_fin.toFinset := by
        intro x hx
        exact h_fin.mem_toFinset.mpr (hs_sub (hs_fin.mem_toFinset.mp hx))
      have h_eq_fin : hs_fin.toFinset = h_fin.toFinset :=
        Finset.eq_of_subset_of_card_le h_sub_fin (by omega)
      have h_eq_set : s = Set.range v := by
        ext x
        have := Finset.ext_iff.mp h_eq_fin x
        simpa using this
      have h_card_img :
          (Finset.univ.image v).card =
            (Finset.univ : Finset (Fin (Module.finrank F V))).card := by
        have h1 : h_fin.toFinset.card = Module.finrank F V := by
          rw [← h_eq_fin, h_card_s]
        have h2 : h_fin.toFinset.card = (Finset.univ.image v).card := by
          congr 1
          ext x
          simp
        rw [← h2, h1]
        simp
      have h_inj : Function.Injective v := by
        intro i j hij
        exact (Finset.card_image_iff.mp h_card_img) (Finset.mem_univ i) (Finset.mem_univ j) hij
      have h_li_range : LinearIndependent F ((↑) : Set.range v → V) := h_eq_set ▸ hs_li
      let e : Fin (Module.finrank F V) ≃ Set.range v :=
        Equiv.ofBijective (fun i => ⟨v i, ⟨i, rfl⟩⟩)
          ⟨fun _ _ h => h_inj (congr_arg Subtype.val h),
            fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
      exact h_li_range.comp e e.injective
    exact ⟨h_li, h_span⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `spanning_full_dim_is_basis` are jointly
satisfiable over `ℝ` in `Fin 2 → ℝ` by the explicit spanning list `(1, 0), (1, 1)`.
-/
lemma spanning_full_dim_is_basis_witness :
    ∃ (v : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → (Fin 2 → ℝ)),
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      (∃ i j : Fin (Module.finrank ℝ (Fin 2 → ℝ)), v i ≠ v j) := by
  have h_dim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  let v : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → (Fin 2 → ℝ) := fun i =>
    if i.val = 0 then ![1, 0] else ![1, 1]
  refine ⟨v, ?_, h_dim, ?_⟩
  · -- Verify that `(1, 0)` and `(1, 1)` span `ℝ²`.
    rw [eq_top_iff]
    intro x _
    let i0 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) := ⟨1, by omega⟩
    have h_v0 : v i0 = ![1, 0] := by simp [v, i0]
    have h_v1 : v i1 = ![1, 1] := by simp [v, i1]
    have h_mem0 : v i0 ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨i0, rfl⟩
    have h_mem1 : v i1 ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨i1, rfl⟩
    have h_decomp : x = (x 0 - x 1) • v i0 + (x 1) • v i1 := by
      ext k
      fin_cases k
      · simp [h_v0, h_v1]
      · simp [h_v0, h_v1]
    rw [h_decomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ h_mem0)
      (Submodule.smul_mem _ _ h_mem1)
  · -- Verify non-degeneracy: `v 0 ≠ v 1`.
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    intro h_eq
    have h_coord : (v ⟨0, by omega⟩) 1 = (v ⟨1, by omega⟩) 1 := congr_fun h_eq 1
    simp [v] at h_coord

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.spanning_full_dim_is_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spanning_full_dim_is_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.spanning_full_dim_is_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spanning_full_dim_is_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
