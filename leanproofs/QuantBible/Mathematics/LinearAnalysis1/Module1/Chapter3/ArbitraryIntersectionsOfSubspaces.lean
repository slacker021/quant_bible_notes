-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Chapter 3 (Module 1 - Formal Vector Spaces)
# Target: Proposition: Arbitrary Intersections of Subspaces
# Markdown Proof: [[Proof of Arbitrary Intersections of Subspaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 1.C, Exercise/Result on Intersections of Subspaces
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` or `ℂ` to an arbitrary `[Field F]`,
  and `V` is equipped with the canonical vector-space typeclasses
  `[AddCommGroup V] [Module F V]`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module1.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that the intersection of any non-empty indexed family of subspaces
of a vector space `V` over a field `F` is a subspace of `V`.
-/
theorem arbitrary_intersections_of_subspaces
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {I : Type*}
    (h_nonempty : Nonempty I)
    (U : I → Submodule F V) :
    ∃ W : Submodule F V, (W : Set V) = ⋂ α : I, (U α : Set V) := by
  -- Milestone 1: Additive identity belongs to every subspace, hence to the intersection.
  have h_zero : (0 : V) ∈ ⋂ α : I, (U α : Set V) := by
    have _ : I := Classical.choice h_nonempty
    refine Set.mem_iInter.mpr ?_
    intro α
    exact (U α).zero_mem
  -- Milestone 2: The intersection is closed under vector addition.
  have h_add : ∀ {u w : V},
      u ∈ ⋂ α : I, (U α : Set V) →
      w ∈ ⋂ α : I, (U α : Set V) →
      u + w ∈ ⋂ α : I, (U α : Set V) := by
    intro u w hu hw
    refine Set.mem_iInter.mpr ?_
    intro α
    have hu_α : u ∈ U α := Set.mem_iInter.mp hu α
    have hw_α : w ∈ U α := Set.mem_iInter.mp hw α
    exact (U α).add_mem hu_α hw_α
  -- Milestone 3: The intersection is closed under scalar multiplication.
  have h_smul : ∀ (a : F) {u : V},
      u ∈ ⋂ α : I, (U α : Set V) →
      a • u ∈ ⋂ α : I, (U α : Set V) := by
    intro a u hu
    refine Set.mem_iInter.mpr ?_
    intro α
    have hu_α : u ∈ U α := Set.mem_iInter.mp hu α
    exact (U α).smul_mem a hu_α
  -- Package the verified subspace criterion into a `Submodule F V`.
  refine ⟨{
    carrier := ⋂ α : I, (U α : Set V)
    zero_mem' := h_zero
    add_mem' := h_add
    smul_mem' := h_smul
  }, rfl⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `arbitrary_intersections_of_subspaces` are jointly
satisfiable using `F = ℝ`, `V = ℝ`, `I = Fin 2`, and `U₁ = U₂ = ⊤`, yielding a
non-empty, nontrivial intersection equal to `Set.univ`.
-/
lemma arbitrary_intersections_of_subspaces_witness :
    ∃ (I : Type) (_ : Nonempty I) (U : I → Submodule ℝ ℝ),
      (⋂ α : I, (U α : Set ℝ)).Nonempty ∧
      (⋂ α : I, (U α : Set ℝ)) = Set.univ ∧
      ∃ x y : ℝ, x ∈ ⋂ α : I, (U α : Set ℝ) ∧
        y ∈ ⋂ α : I, (U α : Set ℝ) ∧ x ≠ y := by
  refine ⟨Fin 2, ⟨0⟩, fun _ => ⊤, ?_, ?_, ?_⟩
  · refine ⟨0, Set.mem_iInter.mpr ?_⟩
    intro _
    exact Submodule.zero_mem ⊤
  · ext v
    simp
  · refine ⟨0, 1, ?_, ?_, by norm_num⟩
    · exact Set.mem_iInter.mpr (fun _ => Submodule.mem_top)
    · exact Set.mem_iInter.mpr (fun _ => Submodule.mem_top)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.arbitrary_intersections_of_subspaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arbitrary_intersections_of_subspaces

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.arbitrary_intersections_of_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arbitrary_intersections_of_subspaces_witness

end QuantBible.LinearAnalysis1.Module1.Chapter3
