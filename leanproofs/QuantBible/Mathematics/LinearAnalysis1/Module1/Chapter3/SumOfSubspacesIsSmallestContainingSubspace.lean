-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 1 - Formal Vector Spaces)
# Chapter: Chapter 3
# Target: Proposition: Sum of Subspaces is the Smallest Containing Subspace
# Markdown Proof: [[Proof that Sum of Subspaces is the Smallest Containing Subspace]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 1.C, Proposition 1.39 / 1.40 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to any `[Field 𝔽]` to state the
  result at the highest valid coordinate-free abstraction. Additional Lean-only
  technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Constructs the carrier set of the sum `U₁ + ⋯ + Uₘ` of a finite family of
subspaces of a vector space `V` over `𝔽`:
`{ v ∈ V | ∃ u : Fin m → V, (∀ k, u k ∈ U k) ∧ ∑ k, u k = v }`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
Definition 1.36 (Sum of Subspaces), ISBN: `978-3-031-41025-3`.
-/
def subspaceSumSet
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ}
    (U : Fin m → Submodule 𝔽 V) : Set V :=
  { v : V | ∃ u : Fin m → V, (∀ k : Fin m, u k ∈ U k) ∧ (∑ k : Fin m, u k) = v }

/--
Verifies that the sum carrier set of a finite family of subspaces satisfies the
subspace criterion and therefore forms a `Submodule 𝔽 V`.
-/
def subspaceSum
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ}
    (U : Fin m → Submodule 𝔽 V) : Submodule 𝔽 V where
  carrier := subspaceSumSet U
  zero_mem' := by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro k
      exact (U k).zero_mem
    · simp
  add_mem' := by
    intro u w hu hw
    rcases hu with ⟨u_comp, hu_mem, hu_sum⟩
    rcases hw with ⟨w_comp, hw_mem, hw_sum⟩
    refine ⟨fun k => u_comp k + w_comp k, ?_, ?_⟩
    · intro k
      exact (U k).add_mem (hu_mem k) (hw_mem k)
    · calc
        ∑ k : Fin m, (u_comp k + w_comp k)
            = (∑ k : Fin m, u_comp k) + (∑ k : Fin m, w_comp k) := by
                exact Finset.sum_add_distrib
        _ = u + w := by
              rw [hu_sum, hw_sum]
  smul_mem' := by
    intro a u hu
    rcases hu with ⟨u_comp, hu_mem, hu_sum⟩
    refine ⟨fun k => a • u_comp k, ?_, ?_⟩
    · intro k
      exact (U k).smul_mem a (hu_mem k)
    · calc
        ∑ k : Fin m, a • u_comp k
            = a • (∑ k : Fin m, u_comp k) := by
                exact (Finset.smul_sum).symm
        _ = a • u := by
              rw [hu_sum]

/--
Verifies that `subspaceSum U` agrees with Mathlib's lattice supremum `⨆ k, U k`.
-/
lemma subspace_sum_eq_iSup
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ}
    (U : Fin m → Submodule 𝔽 V) :
    subspaceSum U = ⨆ k : Fin m, U k := by
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨u_comp, hu_mem, hu_sum⟩
    rw [← hu_sum]
    apply Submodule.sum_mem
    intro k _
    exact Submodule.mem_iSup_of_mem k (hu_mem k)
  · apply iSup_le
    intro j v hv
    classical
    refine ⟨fun k => if k = j then v else 0, ?_, ?_⟩
    · intro k
      by_cases hkj : k = j
      · simp [hkj, hv]
      · simp [hkj, (U k).zero_mem]
    · simp [Finset.sum_ite_eq']

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a finite sum of vectors each belonging to a subspace `W` belongs to `W`.
-/
private lemma finset_sum_mem_submodule
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (W : Submodule 𝔽 V)
    {ι : Type*}
    (s : Finset ι)
    (u : ι → V)
    (h_mem : ∀ k ∈ s, u k ∈ W) :
    (∑ k ∈ s, u k) ∈ W := by
  exact W.sum_mem h_mem

-- Zone 5: Primary Target Theorem
/--
Establishes that for any positive integer `m` and any family of subspaces
`U₁, ..., Uₘ` of a vector space `V` over a field `𝔽`, the sum
`S = U₁ + ⋯ + Uₘ` is a subspace of `V` that contains each summand `Uⱼ` and is
contained in every subspace `W` of `V` containing all `Uₖ`.
-/
theorem sum_of_subspaces_is_smallest_containing_subspace
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (m : ℕ)
    (h_pos : 0 < m)
    (U : Fin m → Submodule 𝔽 V) :
    (∀ j : Fin m, U j ≤ subspaceSum U) ∧
    (∀ W : Submodule 𝔽 V, (∀ k : Fin m, U k ≤ W) → subspaceSum U ≤ W) := by
  have _ : 0 < m := h_pos
  constructor
  · -- Containment of each summand `U j ≤ subspaceSum U`.
    intro j v hv
    classical
    refine ⟨fun k => if k = j then v else 0, ?_, ?_⟩
    · intro k
      by_cases hkj : k = j
      · simp [hkj, hv]
      · simp [hkj, (U k).zero_mem]
    · simp [Finset.sum_ite_eq']
  · -- Minimality among containing subspaces.
    intro W h_sub x hx
    rcases hx with ⟨u_comp, hu_mem, hu_sum⟩
    have h_each_in_W : ∀ k ∈ (Finset.univ : Finset (Fin m)), u_comp k ∈ W := by
      intro k _
      exact h_sub k (hu_mem k)
    have h_sum_in_W : (∑ k : Fin m, u_comp k) ∈ W :=
      finset_sum_mem_submodule W Finset.univ u_comp h_each_in_W
    rwa [hu_sum] at h_sum_in_W

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `sum_of_subspaces_is_smallest_containing_subspace`
are jointly satisfiable with `𝔽 = V = ℝ`, `m = 2`, and `U₁ = U₂ = ⊤`, yielding
a non-trivial subspace sum.
-/
lemma sum_of_subspaces_is_smallest_containing_subspace_witness :
    ∃ (m : ℕ) (U : Fin m → Submodule ℝ ℝ),
      0 < m ∧
      (subspaceSum U : Set ℝ).Nonempty ∧
      (∃ x ∈ subspaceSum U, ∃ y ∈ subspaceSum U, x ≠ y) := by
  refine ⟨2, fun _ => (⊤ : Submodule ℝ ℝ), by norm_num, ?_, ?_⟩
  · exact ⟨0, (subspaceSum (fun _ : Fin 2 => (⊤ : Submodule ℝ ℝ))).zero_mem⟩
  · refine ⟨0, ?_, 1, ?_, by norm_num⟩
    · exact (subspaceSum (fun _ : Fin 2 => (⊤ : Submodule ℝ ℝ))).zero_mem
    · refine ⟨fun k => if k = 0 then (1 : ℝ) else 0, ?_, ?_⟩
      · intro k
        trivial
      · simp [Finset.sum_ite_eq']

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.subspace_sum_eq_iSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_sum_eq_iSup

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.sum_of_subspaces_is_smallest_containing_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_of_subspaces_is_smallest_containing_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.sum_of_subspaces_is_smallest_containing_subspace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_of_subspaces_is_smallest_containing_subspace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3
