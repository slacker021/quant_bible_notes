import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.EquivalenceRelationsTheorem2PartitionEquivalence

/-!
# Audit File for: EquivalenceRelationsTheorem2PartitionEquivalence
# Markdown Proof: [[Proof of the Fundamental Theorem of Equivalence Relations]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops pairwise disjointness (`h_disjoint`): overlapping blocks `{{0, 1}, {1, 2}}` cover `Fin 3`
-- with non-empty blocks, yet `inducedRelation P` fails transitivity.
/--
Demonstrates that removing the pairwise disjointness premise admits a non-empty covering family
on `Fin 3` whose induced relation fails transitivity.
-/
lemma theorem2_drop_disjoint_counterexample :
    ∃ (P : Set (Set (Fin 3))),
      (∀ A ∈ P, A ≠ ∅) ∧
      (⋃₀ P = Set.univ) ∧
      ¬ (∀ x y z : Fin 3,
          inducedRelation P x y → inducedRelation P y z → inducedRelation P x z) := by
  let A : Set (Fin 3) := {0, 1}
  let B : Set (Fin 3) := {1, 2}
  refine ⟨{A, B}, ?_, ?_, ?_⟩
  · intro S hS
    rcases Set.mem_insert_iff.mp hS with rfl | hSB
    · exact Set.ne_empty_iff_nonempty.mpr ⟨0, Set.mem_insert 0 {1}⟩
    · rw [Set.mem_singleton_iff.mp hSB]
      exact Set.ne_empty_iff_nonempty.mpr ⟨1, Set.mem_insert 1 {2}⟩
  · ext x
    constructor
    · intro _
      trivial
    · intro _
      refine Set.mem_sUnion.mpr ?_
      fin_cases x
      · exact ⟨A, Set.mem_insert A {B}, Set.mem_insert 0 {1}⟩
      · exact ⟨A, Set.mem_insert A {B}, Set.mem_insert_of_mem 0 (Set.mem_singleton 1)⟩
      · exact ⟨B, Set.mem_insert_of_mem A (Set.mem_singleton B),
          Set.mem_insert_of_mem 1 (Set.mem_singleton 2)⟩
  · intro h_trans
    have h01 : inducedRelation ({A, B} : Set (Set (Fin 3))) 0 1 :=
      ⟨A, Set.mem_insert A {B}, Set.mem_insert 0 {1},
        Set.mem_insert_of_mem 0 (Set.mem_singleton 1)⟩
    have h12 : inducedRelation ({A, B} : Set (Set (Fin 3))) 1 2 :=
      ⟨B, Set.mem_insert_of_mem A (Set.mem_singleton B), Set.mem_insert 1 {2},
        Set.mem_insert_of_mem 1 (Set.mem_singleton 2)⟩
    have h02 : inducedRelation ({A, B} : Set (Set (Fin 3))) 0 2 := h_trans 0 1 2 h01 h12
    rcases h02 with ⟨S, hS, h0S, h2S⟩
    rcases Set.mem_insert_iff.mp hS with rfl | hSB
    · rcases Set.mem_insert_iff.mp h2S with h20 | h21
      · exact absurd h20 (by decide)
      · exact absurd (Set.mem_singleton_iff.mp h21) (by decide)
    · rw [Set.mem_singleton_iff.mp hSB] at h0S
      rcases Set.mem_insert_iff.mp h0S with h01' | h02'
      · exact absurd h01' (by decide)
      · exact absurd (Set.mem_singleton_iff.mp h02') (by decide)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X : Type*}
    (P : Set (Set X))
    (h_nonempty : ∀ A ∈ P, A ≠ ∅)
    (h_disjoint : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = ∅)
    (h_cover : ⋃₀ P = Set.univ) : True := by
  have _ := h_nonempty
  have _ := h_disjoint
  have _ := h_cover
  fail_if_success
    (have _ : ¬ (quotientFamily (inducedRelation P) = P) := by aesop)
  fail_if_success
    (have _ : ¬ (quotientFamily (inducedRelation P) = P) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks.theorem2_drop_disjoint_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem2_drop_disjoint_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks
