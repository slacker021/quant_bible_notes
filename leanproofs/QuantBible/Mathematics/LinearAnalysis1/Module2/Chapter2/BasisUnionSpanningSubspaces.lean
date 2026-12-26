-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 2
# Target: Theorem: Existence of a Basis within the Union of Spanning Subspaces
# Markdown Proof: [[Proof of Existence of a Basis within the Union of Spanning Subspaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 2.B (Bases), ISBN: 978-3-031-41025-3
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to any `[Field 𝔽]` to state the
  result at the highest valid coordinate-free abstraction. Additional Lean-only
  technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[Module.Finite 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a vector belonging to the span of a basis of a submodule `S` lies in
the span of any set `T : Set V` containing the image of that basis in `V`.
-/
private lemma mem_span_of_mem_submodule_basis
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {S : Submodule 𝔽 V}
    {k : ℕ}
    (b : Module.Basis (Fin k) 𝔽 S)
    {T : Set V}
    (h_sub : ∀ i : Fin k, (b i : V) ∈ T)
    {x : V}
    (hx : x ∈ S) :
    x ∈ Submodule.span 𝔽 T := by
  have hx_eq : ∑ i : Fin k, (b.repr ⟨x, hx⟩ i) • (b i : V) = x := by
    have h_sum : ∑ i : Fin k, (b.repr ⟨x, hx⟩ i) • b i = ⟨x, hx⟩ := b.sum_repr ⟨x, hx⟩
    have h_val : ((∑ i : Fin k, (b.repr ⟨x, hx⟩ i) • b i : S) : V) = x :=
      congrArg Subtype.val h_sum
    calc
      ∑ i : Fin k, (b.repr ⟨x, hx⟩ i) • (b i : V)
          = ((∑ i : Fin k, (b.repr ⟨x, hx⟩ i) • b i : S) : V) := by
              push_cast
              rfl
      _ = x := h_val
  rw [← hx_eq]
  refine Submodule.sum_mem _ ?_
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h_sub i))

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
If `V` is a finite-dimensional vector space over a field `𝔽` and `U, W` are
subspaces of `V` satisfying `U + W = V`, then there exists a finite basis of
`V` every vector of which lies in `U ∪ W`.
-/
theorem exists_basis_subset_union_of_sup_eq_top
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]
    (U W : Submodule 𝔽 V)
    (h_sup : U ⊔ W = ⊤) :
    ∃ (k : ℕ) (b : Module.Basis (Fin k) 𝔽 V),
      ∀ i : Fin k, b i ∈ (U : Set V) ∪ (W : Set V) := by
  -- Milestone 1: Extract finite bases for the subspaces U and W.
  let bU : Module.Basis (Fin (Module.finrank 𝔽 U)) 𝔽 U := Module.finBasis 𝔽 U
  let bW : Module.Basis (Fin (Module.finrank 𝔽 W)) 𝔽 W := Module.finBasis 𝔽 W
  -- Milestone 2: Concatenate the two bases into a single finite list L in V.
  let L : Fin (Module.finrank 𝔽 U + Module.finrank 𝔽 W) → V :=
    Fin.addCases (fun i => (bU i : V)) (fun j => (bW j : V))
  have hL_mem : ∀ idx, L idx ∈ (U : Set V) ∪ (W : Set V) := by
    intro idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      simp [L]
    · intro j
      simp [L]
  have hL_U : ∀ i, (bU i : V) ∈ Set.range L := by
    intro i
    exact ⟨Fin.castAdd (Module.finrank 𝔽 W) i, by simp [L]⟩
  have hL_W : ∀ j, (bW j : V) ∈ Set.range L := by
    intro j
    exact ⟨Fin.natAdd (Module.finrank 𝔽 U) j, by simp [L]⟩
  -- Milestone 3: Verify that L spans V = U + W.
  have hL_span : Submodule.span 𝔽 (Set.range L) = ⊤ := by
    refine top_unique ?_
    intro v _
    have hv_sup : v ∈ U ⊔ W := by rw [h_sup]; trivial
    rcases Submodule.mem_sup.mp hv_sup with ⟨u, hu, w, hw, rfl⟩
    have hu_span : u ∈ Submodule.span 𝔽 (Set.range L) :=
      mem_span_of_mem_submodule_basis bU hL_U hu
    have hw_span : w ∈ Submodule.span 𝔽 (Set.range L) :=
      mem_span_of_mem_submodule_basis bW hL_W hw
    exact Submodule.add_mem _ hu_span hw_span
  -- Milestone 4: Extract a linearly independent spanning subset s ⊆ Set.range L.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent 𝔽 (Set.range L)
  have hs_span_top : Submodule.span 𝔽 s = ⊤ := hs_span.trans hL_span
  have hs_fin : s.Finite := (Set.finite_range L).subset hs_sub
  let : Fintype s := hs_fin.fintype
  -- Milestone 5: Form the basis on s and reindex by Fin (Fintype.card s).
  let b_s : Module.Basis s 𝔽 V := Module.Basis.mk hs_li (by
    simpa [Subtype.range_coe] using hs_span_top.ge)
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let b : Module.Basis (Fin (Fintype.card s)) 𝔽 V := b_s.reindex e
  refine ⟨Fintype.card s, b, ?_⟩
  intro i
  have hb_eq : b i = ((e.symm i : s) : V) := by
    simp [b, b_s, Module.Basis.reindex_apply]
  rw [hb_eq]
  rcases hs_sub (e.symm i).property with ⟨idx, hidx⟩
  rw [← hidx]
  exact hL_mem idx

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `exists_basis_subset_union_of_sup_eq_top` are
jointly satisfiable by proper, non-zero subspaces `U = span {(1, 0)}` and
`W = span {(1, 1)}` of `ℝ²` satisfying `U + W = ℝ²`.
-/
lemma exists_basis_subset_union_of_sup_eq_top_witness :
    ∃ (U W : Submodule ℝ (Fin 2 → ℝ)),
      U ⊔ W = ⊤ ∧
      U ≠ ⊥ ∧
      W ≠ ⊥ ∧
      U ≠ ⊤ ∧
      W ≠ ⊤ := by
  let u₀ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let w₀ : Fin 2 → ℝ := fun _ => 1
  let U : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {u₀}
  let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {w₀}
  refine ⟨U, W, ?_, ?_, ?_, ?_, ?_⟩
  · refine top_unique ?_
    intro x _
    have hx : x = (x 0 - x 1) • u₀ + x 1 • w₀ := by
      ext i
      fin_cases i <;> simp [u₀, w₀]
    rw [hx]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u₀))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w₀))
  · intro hU
    have hu_mem : u₀ ∈ U := Submodule.subset_span (Set.mem_singleton u₀)
    rw [hU] at hu_mem
    have h0 : u₀ 0 = 0 := congrFun (Submodule.mem_bot ℝ |>.mp hu_mem) 0
    simp [u₀] at h0
  · intro hW
    have hw_mem : w₀ ∈ W := Submodule.subset_span (Set.mem_singleton w₀)
    rw [hW] at hw_mem
    have h0 : w₀ 0 = 0 := congrFun (Submodule.mem_bot ℝ |>.mp hw_mem) 0
    simp [w₀] at h0
  · intro hU
    have hw_mem : w₀ ∈ U := by rw [hU]; trivial
    rcases Submodule.mem_span_singleton.mp hw_mem with ⟨c, hc⟩
    have h1 : (c • u₀) 1 = w₀ 1 := congrFun hc 1
    simp [u₀, w₀] at h1
  · intro hW
    have hu_mem : u₀ ∈ W := by rw [hW]; trivial
    rcases Submodule.mem_span_singleton.mp hu_mem with ⟨c, hc⟩
    have h0 : (c • w₀) 0 = u₀ 0 := congrFun hc 0
    have h1 : (c • w₀) 1 = u₀ 1 := congrFun hc 1
    simp [u₀, w₀] at h0 h1
    linarith

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.exists_basis_subset_union_of_sup_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_subset_union_of_sup_eq_top

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.exists_basis_subset_union_of_sup_eq_top_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_subset_union_of_sup_eq_top_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2
