-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.IndependentLeSpanning
import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.UniquenessBasisClassification
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces / Chapter 3
# Target: Theorem: Invariance of Basis Length
# Markdown Proof: [[Proof of Invariance of Basis Length]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 2.34
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: The Markdown statement specifies a scalar field in `{ℝ, ℂ}` and
  a finite-dimensional vector space `V` with two finite bases `B₁` and `B₂` of lengths `m`
  and `n`. This formalization generalizes the scalar field to an arbitrary `[Field 𝔽]` and
  represents bases via `Chapter2.IsFiniteBasis 𝔽`. Finite-dimensionality is automatically
  implied by the existence of a finite basis.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

open QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1
open QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that the range of the indexing map `fun i : Fin b.length => b[i]` equals
the membership set `{v : V | v ∈ b}`.
-/
private lemma range_get_eq_mem_set {V : Type*} (b : List V) :
    Set.range (fun i : Fin b.length => b[i]) = {v : V | v ∈ b} := by
  ext v
  simp [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

/--
Shows that in the zero vector space, any finite basis must be the empty list.
-/
private lemma eq_nil_of_is_finite_basis_of_zero_space
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (h_zero : ∀ v : V, v = 0)
    (b : List V)
    (h_basis : IsFiniteBasis 𝔽 b) :
    b = [] := by
  cases b with
  | nil => rfl
  | cons v rest =>
    have h_v_zero : v = 0 := h_zero v
    have h_ne_zero : (v :: rest)[(0 : Fin (v :: rest).length)] ≠ 0 :=
      h_basis.1.ne_zero (0 : Fin (v :: rest).length)
    exact (h_ne_zero h_v_zero).elim

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that any two finite bases `b₁` and `b₂` of a vector space `V` over a field `𝔽`
have identical length.
-/
theorem invariance_of_basis_length
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (b₁ b₂ : List V)
    (h_b1 : IsFiniteBasis 𝔽 b₁)
    (h_b2 : IsFiniteBasis 𝔽 b₂) :
    b₁.length = b₂.length := by
  by_cases h_zero : ∀ v : V, v = 0
  · -- Boundary Case: The Zero Space (V = {0_V}).
    have h_b1_nil : b₁ = [] := eq_nil_of_is_finite_basis_of_zero_space h_zero b₁ h_b1
    have h_b2_nil : b₂ = [] := eq_nil_of_is_finite_basis_of_zero_space h_zero b₂ h_b2
    simp [h_b1_nil, h_b2_nil]
  · -- General Case: V ≠ {0_V}.
    -- Milestone 1: Rewrite spanning hypotheses in terms of `Set.range`.
    have h_span1 : Submodule.span 𝔽 (Set.range (fun i : Fin b₁.length => b₁[i])) = ⊤ := by
      rw [range_get_eq_mem_set]
      exact h_b1.2
    have h_span2 : Submodule.span 𝔽 (Set.range (fun i : Fin b₂.length => b₂[i])) = ⊤ := by
      rw [range_get_eq_mem_set]
      exact h_b2.2
    -- Milestone 2: Apply the length bound to `b₁` (independent) and `b₂` (spanning).
    have h_le : b₁.length ≤ b₂.length :=
      independent_le_spanning
        (fun i : Fin b₁.length => b₁[i])
        (fun i : Fin b₂.length => b₂[i])
        h_b1.1
        h_span2
    -- Milestone 3: Apply the length bound symmetrically to `b₂` (independent) and `b₁` (spanning).
    have h_ge : b₂.length ≤ b₁.length :=
      independent_le_spanning
        (fun i : Fin b₂.length => b₂[i])
        (fun i : Fin b₁.length => b₁[i])
        h_b2.1
        h_span1
    -- Milestone 4: Conclude equality by antisymmetry.
    exact le_antisymm h_le h_ge

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `invariance_of_basis_length` are jointly satisfiable in `ℝ²`
with the distinct bases `B₁ = [(1, 0), (0, 1)]` and `B₂ = [(1, 0), (1, 1)]`, both of length `2`.
-/
lemma invariance_of_basis_length_witness :
    ∃ (b₁ b₂ : List (Fin 2 → ℝ)),
      IsFiniteBasis ℝ b₁ ∧
      IsFiniteBasis ℝ b₂ ∧
      b₁ ≠ b₂ ∧
      b₁.length = 2 ∧
      b₂.length = 2 := by
  let e1 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let e2 : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
  let f2 : Fin 2 → ℝ := fun _ => 1
  let b₁ : List (Fin 2 → ℝ) := [e1, e2]
  let b₂ : List (Fin 2 → ℝ) := [e1, f2]
  refine ⟨b₁, b₂, ?_, ?_, ?_, rfl, rfl⟩
  · constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : g 0 = 0 := by
        have := congr_fun hg 0
        simpa [b₁, e1, e2, Fin.sum_univ_two] using this
      have h1 : g 1 = 0 := by
        have := congr_fun hg 1
        simpa [b₁, e1, e2, Fin.sum_univ_two] using this
      fin_cases i <;> assumption
    · apply le_antisymm le_top
      intro x _
      have hx : x = x 0 • e1 + x 1 • e2 := by
        ext i
        fin_cases i <;> simp [e1, e2]
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b₁])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b₁])))
  · constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 : g 1 = 0 := by
        have := congr_fun hg 1
        simpa [b₂, e1, f2, Fin.sum_univ_two] using this
      have h0 : g 0 = 0 := by
        have := congr_fun hg 0
        simpa [b₂, e1, f2, Fin.sum_univ_two, h1] using this
      fin_cases i <;> assumption
    · apply le_antisymm le_top
      intro x _
      have hx : x = (x 0 - x 1) • e1 + x 1 • f2 := by
        ext i
        fin_cases i <;> simp [e1, f2]
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b₂])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b₂])))
  · intro h_eq
    have h_elem : e2 = f2 := by
      have := congr_arg (fun l : List (Fin 2 → ℝ) => l[1]?) h_eq
      simpa [b₁, b₂] using this
    have h0 := congr_fun h_elem 0
    norm_num [e2, f2] at h0

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.invariance_of_basis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariance_of_basis_length

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.invariance_of_basis_length_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariance_of_basis_length_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
