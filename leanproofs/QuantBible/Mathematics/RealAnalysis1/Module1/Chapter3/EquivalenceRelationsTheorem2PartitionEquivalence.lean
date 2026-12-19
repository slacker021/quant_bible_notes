-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.EquivalenceRelationsTheorem1QuotientPartition

/-!
# Volume: Mathematics - Real Analysis 1
# Chapter: Module 1 - Chapter 3 - Cartesian Products and Relations
# Target: Theorem: Fundamental Theorem of Equivalence Relations (Theorem 2)
# Markdown Proof: [[Proof of the Fundamental Theorem of Equivalence Relations]]
# Primary Source: Paul R. Halmos, *Naive Set Theory*, 1960, Section 7 (ISBN: 978-0-387-90092-6)
# Signature Fidelity Note: The three partition axioms, equivalence relation conclusion, quotient
  recovery identity, and uniqueness clause mirror the Markdown statement block and proof 1-to-1.
  Non-emptiness of `X` is certified in the non-vacuity witness lemma. Additional Lean-only
  technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the binary relation `R_P` induced by a family `P` of subsets of `X`: two elements `x`
and `y` are related if and only if there exists a block `A ∈ P` containing both `x` and `y`.

**Reference:** Paul R. Halmos, *Naive Set Theory*, 1960, Section 7, ISBN: `978-0-387-90092-6`.
-/
def inducedRelation {X : Type*} (P : Set (Set X)) (x y : X) : Prop :=
  ∃ A ∈ P, x ∈ A ∧ y ∈ A

/--
Verifies that `inducedRelation` collapses to the universal relation on the trivial one-block
partition `{Set.univ}`.
-/
lemma induced_relation_univ {X : Type*} (x y : X) :
    inducedRelation ({Set.univ} : Set (Set X)) x y ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨Set.univ, Set.mem_singleton Set.univ, trivial, trivial⟩

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that two blocks in a pairwise disjoint family sharing a common element must be equal.
-/
private lemma block_eq_of_mem
    {X : Type*}
    {P : Set (Set X)}
    (h_disjoint : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = ∅)
    {A B : Set X}
    {x : X}
    (hA : A ∈ P)
    (hB : B ∈ P)
    (hxA : x ∈ A)
    (hxB : x ∈ B) :
    A = B := by
  classical
  by_contra h_ne
  have h_empty : A ∩ B = ∅ := h_disjoint A hA B hB h_ne
  have hx_inter : x ∈ A ∩ B := ⟨hxA, hxB⟩
  rw [h_empty] at hx_inter
  exact hx_inter

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Theorem 2 of the Fundamental Theorem of Equivalence Relations: any partition `P` of `X`
induces a unique equivalence relation `inducedRelation P` whose quotient family equals `P`.
-/
theorem equivalence_relations_theorem2_partition_equivalence
    {X : Type*}
    (P : Set (Set X))
    (h_nonempty : ∀ A ∈ P, A ≠ ∅)
    (h_disjoint : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = ∅)
    (h_cover : ⋃₀ P = Set.univ) :
    ((∀ x : X, inducedRelation P x x) ∧
     (∀ x y : X, inducedRelation P x y → inducedRelation P y x) ∧
     (∀ x y z : X,
       inducedRelation P x y → inducedRelation P y z → inducedRelation P x z)) ∧
    (quotientFamily (inducedRelation P) = P) ∧
    (∀ R' : X → X → Prop,
      (∀ x : X, R' x x) →
      (∀ x y : X, R' x y → R' y x) →
      (∀ x y z : X, R' x y → R' y z → R' x z) →
      quotientFamily R' = P →
      ∀ x y : X, R' x y ↔ inducedRelation P x y) := by
  -- Milestone 1: Reflexivity, symmetry, and transitivity of `inducedRelation P`.
  have h_refl : ∀ x : X, inducedRelation P x x := by
    intro x
    have hx_univ : x ∈ ⋃₀ P := by
      rw [h_cover]
      trivial
    rcases Set.mem_sUnion.mp hx_univ with ⟨A, hA, hxA⟩
    exact ⟨A, hA, hxA, hxA⟩
  have h_symm : ∀ x y : X, inducedRelation P x y → inducedRelation P y x := by
    intro x y hxy
    rcases hxy with ⟨A, hA, hxA, hyA⟩
    exact ⟨A, hA, hyA, hxA⟩
  have h_trans :
      ∀ x y z : X, inducedRelation P x y → inducedRelation P y z → inducedRelation P x z := by
    intro x y z hxy hyz
    rcases hxy with ⟨A, hA, hxA, hyA⟩
    rcases hyz with ⟨B, hB, hyB, hzB⟩
    have hAB : A = B := block_eq_of_mem h_disjoint hA hB hyA hyB
    rw [← hAB] at hzB
    exact ⟨A, hA, hxA, hzB⟩
  -- Milestone 2: Partition recovery `X / R_P = P`.
  have h_class_eq :
      ∀ {A : Set X} {x : X}, A ∈ P → x ∈ A → equivClass (inducedRelation P) x = A := by
    intro A x hA hxA
    ext y
    constructor
    · rintro ⟨B, hB, hyB, hxB⟩
      have hBA : B = A := block_eq_of_mem h_disjoint hB hA hxB hxA
      rw [← hBA]
      exact hyB
    · intro hyA
      exact ⟨A, hA, hyA, hxA⟩
  have h_recovery : quotientFamily (inducedRelation P) = P := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      have hx_univ : x ∈ ⋃₀ P := by
        rw [h_cover]
        trivial
      rcases Set.mem_sUnion.mp hx_univ with ⟨B, hB, hxB⟩
      rw [h_class_eq hB hxB]
      exact hB
    · intro hA
      have hA_nonempty : A.Nonempty := Set.ne_empty_iff_nonempty.mp (h_nonempty A hA)
      rcases hA_nonempty with ⟨x, hxA⟩
      exact ⟨x, (h_class_eq hA hxA).symm⟩
  -- Milestone 3: Uniqueness of the equivalence relation whose quotient family is `P`.
  have h_unique :
      ∀ R' : X → X → Prop,
        (∀ x : X, R' x x) →
        (∀ x y : X, R' x y → R' y x) →
        (∀ x y z : X, R' x y → R' y z → R' x z) →
        quotientFamily R' = P →
        ∀ x y : X, R' x y ↔ inducedRelation P x y := by
    intro R' hR'_refl hR'_symm hR'_trans hR'_quot x y
    have h_cx_in_P : equivClass R' x ∈ P := by
      rw [← hR'_quot]
      exact ⟨x, rfl⟩
    have h_cy_in_P : equivClass R' y ∈ P := by
      rw [← hR'_quot]
      exact ⟨y, rfl⟩
    constructor
    · intro hxy
      have h_cx_eq_cy : equivClass R' x = equivClass R' y := by
        ext z
        exact ⟨fun hzx => hR'_trans z x y hzx hxy,
          fun hzy => hR'_trans z y x hzy (hR'_symm x y hxy)⟩
      have hx_in_cy : x ∈ equivClass R' y := by
        rw [← h_cx_eq_cy]
        exact hR'_refl x
      have hy_in_cy : y ∈ equivClass R' y := hR'_refl y
      exact ⟨equivClass R' y, h_cy_in_P, hx_in_cy, hy_in_cy⟩
    · rintro ⟨A, hA, hxA, hyA⟩
      have h_cx_eq_A : equivClass R' x = A :=
        block_eq_of_mem h_disjoint h_cx_in_P hA (hR'_refl x) hxA
      have h_cy_eq_A : equivClass R' y = A :=
        block_eq_of_mem h_disjoint h_cy_in_P hA (hR'_refl y) hyA
      have h_cx_eq_cy : equivClass R' x = equivClass R' y := h_cx_eq_A.trans h_cy_eq_A.symm
      have hx_in_cy : x ∈ equivClass R' y := by
        rw [← h_cx_eq_cy]
        exact hR'_refl x
      exact hx_in_cy
  exact ⟨⟨h_refl, h_symm, h_trans⟩, h_recovery, h_unique⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `equivalence_relations_theorem2_partition_equivalence` are jointly
satisfiable by the even/odd parity partition of `ℕ`, with two distinct non-empty blocks.
-/
lemma equivalence_relations_theorem2_partition_equivalence_witness :
    ∃ (P : Set (Set ℕ)),
      (∀ A ∈ P, A ≠ ∅) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = ∅) ∧
      (⋃₀ P = Set.univ) ∧
      P.Nonempty ∧
      (∃ A ∈ P, ∃ B ∈ P, A ≠ B) := by
  let E : Set ℕ := {n : ℕ | n % 2 = 0}
  let O : Set ℕ := {n : ℕ | n % 2 = 1}
  have hEO_ne : E ≠ O := by
    intro h_eq
    have h0 : (0 : ℕ) ∈ O := by
      rw [← h_eq]
      change (0 : ℕ) % 2 = 0
      decide
    change (0 : ℕ) % 2 = 1 at h0
    exact absurd h0 (by decide)
  have hEO_inter : E ∩ O = ∅ := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hE hO
    change n % 2 = 0 at hE
    change n % 2 = 1 at hO
    omega
  refine ⟨{E, O}, ?_, ?_, ?_, ⟨E, Set.mem_insert E {O}⟩, ?_⟩
  · intro A hA
    rcases Set.mem_insert_iff.mp hA with rfl | hAO
    · exact Set.ne_empty_iff_nonempty.mpr ⟨0, by change (0 : ℕ) % 2 = 0; decide⟩
    · rw [Set.mem_singleton_iff.mp hAO]
      exact Set.ne_empty_iff_nonempty.mpr ⟨1, by change (1 : ℕ) % 2 = 1; decide⟩
  · intro A hA B hB hAB
    rcases Set.mem_insert_iff.mp hA with rfl | hAO <;>
    rcases Set.mem_insert_iff.mp hB with rfl | hBO
    · exact False.elim (hAB rfl)
    · rw [Set.mem_singleton_iff.mp hBO]
      exact hEO_inter
    · rw [Set.mem_singleton_iff.mp hAO, Set.inter_comm]
      exact hEO_inter
    · rw [Set.mem_singleton_iff.mp hAO, Set.mem_singleton_iff.mp hBO] at hAB
      exact False.elim (hAB rfl)
  · ext n
    constructor
    · intro _
      trivial
    · intro _
      refine Set.mem_sUnion.mpr ?_
      by_cases h : n % 2 = 0
      · exact ⟨E, Set.mem_insert E {O}, h⟩
      · exact ⟨O, Set.mem_insert_of_mem E (Set.mem_singleton O), by change n % 2 = 1; omega⟩
  · exact ⟨E, Set.mem_insert E {O}, O, Set.mem_insert_of_mem E (Set.mem_singleton O), hEO_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.induced_relation_univ' does not depend on any axioms
-/
#guard_msgs in
#print axioms induced_relation_univ

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.equivalence_relations_theorem2_partition_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_relations_theorem2_partition_equivalence

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.equivalence_relations_theorem2_partition_equivalence_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_relations_theorem2_partition_equivalence_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3
