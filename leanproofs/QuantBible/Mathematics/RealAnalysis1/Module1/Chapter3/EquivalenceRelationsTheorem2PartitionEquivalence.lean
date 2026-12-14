import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Fundamental Theorem of Equivalence Relations — Theorem 2

Formalization of `# Theorem 2` from the proof of the Fundamental Theorem of Equivalence
Relations: for a non-empty set `X` and an arbitrary partition `P` of `X`, the induced binary
relation `R_P` defined by

  `x R_P y ↔ ∃ A ∈ P, x ∈ A ∧ y ∈ A`

is an equivalence relation on `X` whose quotient set `X / R_P` equals `P`, and `R_P` is the
unique equivalence relation on `X` with quotient set `P`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3
namespace EquivalenceRelationsTheorem2PartitionEquivalence

/-- A collection `P : Set (Set X)` is a partition of `X` if every block is non-empty,
the blocks are collectively exhaustive over `X`, and any two intersecting blocks coincide. -/
structure IsPartition {X : Type*} (P : Set (Set X)) : Prop where
  nonempty_blocks : ∀ A ∈ P, A.Nonempty
  exhaustive : ∀ x : X, ∃ A ∈ P, x ∈ A
  pairwise_disjoint : ∀ A ∈ P, ∀ B ∈ P, (A ∩ B).Nonempty → A = B

/-- **Step (11)**: The binary relation `R_P` on `X` induced by a partition `P`. -/
def inducedRel {X : Type*} (P : Set (Set X)) (x y : X) : Prop :=
  ∃ A ∈ P, x ∈ A ∧ y ∈ A

/-- Equivalence class `[x]_R = {y ∈ X | y R x}`. -/
def equivClass {X : Type*} (R : X → X → Prop) (x : X) : Set X :=
  {y : X | R y x}

/-- Quotient set `X / R = {[x]_R | x ∈ X}`. -/
def quotientSet {X : Type*} (R : X → X → Prop) : Set (Set X) :=
  {S : Set X | ∃ x : X, S = equivClass R x}

/-- **Step (11) (iff form)**: Definitional characterization of `inducedRel`. -/
theorem inducedRel_iff {X : Type*} (P : Set (Set X)) (x y : X) :
    inducedRel P x y ↔ ∃ A ∈ P, x ∈ A ∧ y ∈ A :=
  Iff.rfl

/-- **Step (12) (Reflexivity)**: Every `x ∈ X` satisfies `x R_P x`. -/
theorem inducedRel_refl {X : Type*} {P : Set (Set X)} (hP : IsPartition P) (x : X) :
    inducedRel P x x := by
  rcases hP.exhaustive x with ⟨A, hAP, hxA⟩
  exact ⟨A, hAP, hxA, hxA⟩

/-- **Step (13) (Symmetry)**: `x R_P y` implies `y R_P x`. -/
theorem inducedRel_symm {X : Type*} {P : Set (Set X)} {x y : X}
    (hxy : inducedRel P x y) : inducedRel P y x := by
  rcases hxy with ⟨A, hAP, hxA, hyA⟩
  exact ⟨A, hAP, hyA, hxA⟩

/-- **Steps (14)–(16) (Transitivity)**: `x R_P y` and `y R_P z` imply `x R_P z`. -/
theorem inducedRel_trans {X : Type*} {P : Set (Set X)} (hP : IsPartition P)
    {x y z : X} (hxy : inducedRel P x y) (hyz : inducedRel P y z) :
    inducedRel P x z := by
  rcases hxy with ⟨A, hAP, hxA, hyA⟩
  rcases hyz with ⟨B, hBP, hyB, hzB⟩
  have hAB : A = B := hP.pairwise_disjoint A hAP B hBP ⟨y, hyA, hyB⟩
  rw [← hAB] at hzB
  exact ⟨A, hAP, hxA, hzB⟩

/-- `inducedRel P` is an equivalence relation on `X`. -/
theorem inducedRel_equivalence {X : Type*} {P : Set (Set X)} (hP : IsPartition P) :
    Equivalence (inducedRel P) where
  refl := inducedRel_refl hP
  symm := inducedRel_symm
  trans := inducedRel_trans hP

/-- Every `x : X` belongs to a unique block of the partition `P`. -/
theorem existsUnique_block {X : Type*} {P : Set (Set X)} (hP : IsPartition P) (x : X) :
    ∃! A : Set X, A ∈ P ∧ x ∈ A := by
  rcases hP.exhaustive x with ⟨A, hAP, hxA⟩
  refine ⟨A, ⟨hAP, hxA⟩, ?_⟩
  rintro B ⟨hBP, hxB⟩
  exact hP.pairwise_disjoint B hBP A hAP ⟨x, hxB, hxA⟩

/-- The unique partition block `A_x ∈ P` containing `x : X`. -/
noncomputable def uniqueBlock {X : Type*} {P : Set (Set X)}
    (hP : IsPartition P) (x : X) : Set X :=
  Classical.choose (hP.exhaustive x)

theorem uniqueBlock_mem {X : Type*} {P : Set (Set X)} (hP : IsPartition P) (x : X) :
    uniqueBlock hP x ∈ P :=
  (Classical.choose_spec (hP.exhaustive x)).1

theorem mem_uniqueBlock {X : Type*} {P : Set (Set X)} (hP : IsPartition P) (x : X) :
    x ∈ uniqueBlock hP x :=
  (Classical.choose_spec (hP.exhaustive x)).2

theorem eq_uniqueBlock_of_mem {X : Type*} {P : Set (Set X)} (hP : IsPartition P)
    {x : X} {A : Set X} (hAP : A ∈ P) (hxA : x ∈ A) :
    A = uniqueBlock hP x :=
  hP.pairwise_disjoint A hAP (uniqueBlock hP x) (uniqueBlock_mem hP x)
    ⟨x, hxA, mem_uniqueBlock hP x⟩

/-- **Steps (17)–(18)**: `[x]_{R_P} = A_x` for every `x : X`. -/
theorem equivClass_inducedRel_eq_uniqueBlock {X : Type*} {P : Set (Set X)}
    (hP : IsPartition P) (x : X) :
    equivClass (inducedRel P) x = uniqueBlock hP x := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨A, hAP, hyA, hxA⟩
    have hA : A = uniqueBlock hP x := eq_uniqueBlock_of_mem hP hAP hxA
    rwa [← hA]
  · intro hy
    exact ⟨uniqueBlock hP x, uniqueBlock_mem hP x, hy, mem_uniqueBlock hP x⟩

/-- **Step (19)**: The quotient set `X / R_P` recovers the partition `P`. -/
theorem quotientSet_inducedRel_eq {X : Type*} {P : Set (Set X)} (hP : IsPartition P) :
    quotientSet (inducedRel P) = P := by
  apply Set.ext
  intro S
  constructor
  · rintro ⟨x, rfl⟩
    rw [equivClass_inducedRel_eq_uniqueBlock hP x]
    exact uniqueBlock_mem hP x
  · intro hSP
    rcases hP.nonempty_blocks S hSP with ⟨x, hxS⟩
    refine ⟨x, ?_⟩
    rw [equivClass_inducedRel_eq_uniqueBlock hP x]
    exact eq_uniqueBlock_of_mem hP hSP hxS

/-- Equivalence classes coincide if and only if their representatives are related. -/
theorem rel_iff_equivClass_eq {X : Type*} {R' : X → X → Prop}
    (hR' : Equivalence R') (x y : X) :
    R' x y ↔ equivClass R' x = equivClass R' y := by
  constructor
  · intro hxy
    apply Set.ext
    intro z
    constructor
    · intro hzx
      exact hR'.trans hzx hxy
    · intro hzy
      exact hR'.trans hzy (hR'.symm hxy)
  · intro heq
    have hx : x ∈ equivClass R' x := hR'.refl x
    rw [heq] at hx
    exact hx

/-- If `R'` is an equivalence relation with `X / R' = P`, then `[x]_{R'} = A_x`. -/
theorem equivClass_eq_uniqueBlock_of_quotientSet_eq {X : Type*} {P : Set (Set X)}
    (hP : IsPartition P) {R' : X → X → Prop} (hR' : Equivalence R')
    (hq : quotientSet R' = P) (x : X) :
    equivClass R' x = uniqueBlock hP x := by
  have hmemP : equivClass R' x ∈ P := by
    rw [← hq]
    exact ⟨x, rfl⟩
  exact eq_uniqueBlock_of_mem hP hmemP (hR'.refl x)

/-- `A_x = A_y` if and only if some block `A ∈ P` contains both `x` and `y`. -/
theorem uniqueBlock_eq_iff_exists_mem {X : Type*} {P : Set (Set X)}
    (hP : IsPartition P) (x y : X) :
    uniqueBlock hP x = uniqueBlock hP y ↔ ∃ A ∈ P, x ∈ A ∧ y ∈ A := by
  constructor
  · intro hxy
    refine ⟨uniqueBlock hP x, uniqueBlock_mem hP x, mem_uniqueBlock hP x, ?_⟩
    rw [hxy]
    exact mem_uniqueBlock hP y
  · rintro ⟨A, hAP, hxA, hyA⟩
    have hAx : A = uniqueBlock hP x := eq_uniqueBlock_of_mem hP hAP hxA
    have hAy : A = uniqueBlock hP y := eq_uniqueBlock_of_mem hP hAP hyA
    exact hAx.symm.trans hAy

/-- **Step (20) (Uniqueness)**: Any equivalence relation `R'` with `X / R' = P`
equals `inducedRel P`. -/
theorem inducedRel_unique {X : Type*} {P : Set (Set X)} (hP : IsPartition P)
    {R' : X → X → Prop} (hR' : Equivalence R') (hq : quotientSet R' = P) :
    R' = inducedRel P := by
  funext x y
  apply propext
  calc
    R' x y ↔ equivClass R' x = equivClass R' y := rel_iff_equivClass_eq hR' x y
    _ ↔ uniqueBlock hP x = uniqueBlock hP y := by
      rw [equivClass_eq_uniqueBlock_of_quotientSet_eq hP hR' hq x,
        equivClass_eq_uniqueBlock_of_quotientSet_eq hP hR' hq y]
    _ ↔ ∃ A ∈ P, x ∈ A ∧ y ∈ A := uniqueBlock_eq_iff_exists_mem hP x y
    _ ↔ inducedRel P x y := (inducedRel_iff P x y).symm

/-- **Fundamental Theorem of Equivalence Relations — Theorem 2 (Explicit Form)**:
For any partition `P` of a non-empty set `X`, `inducedRel P` is an equivalence relation on `X`
whose quotient set equals `P`, and it is the unique such equivalence relation. -/
theorem partition_induces_unique_equivalence
    {X : Type*} [Nonempty X] {P : Set (Set X)} (hP : IsPartition P) :
    Equivalence (inducedRel P) ∧
      quotientSet (inducedRel P) = P ∧
      ∀ R' : X → X → Prop, Equivalence R' → quotientSet R' = P → R' = inducedRel P :=
  ⟨inducedRel_equivalence hP,
    quotientSet_inducedRel_eq hP,
    fun _ hR' hq ↦ inducedRel_unique hP hR' hq⟩

/-- **Fundamental Theorem of Equivalence Relations — Theorem 2 (Existence and Uniqueness)**:
Any partition `P` of a non-empty set `X` induces a unique equivalence relation `R` on `X`
whose quotient set `X / R` equals `P`. -/
theorem fundamental_theorem_equivalence_relations_theorem2
    {X : Type*} [Nonempty X] {P : Set (Set X)} (hP : IsPartition P) :
    ∃! R : X → X → Prop, Equivalence R ∧ quotientSet R = P :=
  ⟨inducedRel P,
    ⟨inducedRel_equivalence hP, quotientSet_inducedRel_eq hP⟩,
    fun _ ⟨hR', hq⟩ ↦ inducedRel_unique hP hR' hq⟩

end EquivalenceRelationsTheorem2PartitionEquivalence
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3
