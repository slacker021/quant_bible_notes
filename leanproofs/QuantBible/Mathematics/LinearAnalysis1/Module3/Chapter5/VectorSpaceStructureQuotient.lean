-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 5 - Products and Quotients of Vector Spaces
# Target: Theorem: Vector Space Structure of the Quotient Space
# Markdown Proof: [[Proof of Vector Space Structure of the Quotient Space]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Theorem 3.89 (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Generalizes the scalar field `F` from `ℝ` or `ℂ` to an arbitrary
  `[Field F]` because the proof uses only field axioms. The ambient vector space `V` is an
  arbitrary `[AddCommGroup V] [Module F V]`, and `U : Submodule F V` is an arbitrary subspace.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- None; canonical Mathlib types `Submodule` and `V ⧸ U` are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Rewrites the difference of sums in a vector space as the sum of differences.
-/
private lemma sub_add_eq_sub_add_sub {V : Type*} [AddCommGroup V]
    (v₁ v₂ w₁ w₂ : V) :
    (v₁ + w₁) - (v₂ + w₂) = (v₁ - v₂) + (w₁ - w₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  calc
    (v₁ + w₁) + (-v₂ + -w₂) = v₁ + (w₁ + (-v₂ + -w₂)) := add_assoc _ _ _
    _ = v₁ + ((-v₂ + w₁) + -w₂) := by rw [← add_assoc w₁, add_comm w₁ (-v₂)]
    _ = v₁ + (-v₂ + (w₁ + -w₂)) := by rw [add_assoc (-v₂)]
    _ = (v₁ + -v₂) + (w₁ + -w₂) := (add_assoc _ _ _).symm

-- Zone 5: Primary Target Theorem
/--
Verifies the zero-subspace boundary case: when `U = ⊥`, two translates agree if and only if
their representatives are equal.
-/
lemma quotient_bot_eq_iff
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (u v : V) :
    (Submodule.Quotient.mk (p := (⊥ : Submodule F V)) u =
      Submodule.Quotient.mk (p := (⊥ : Submodule F V)) v) ↔ u = v := by
  rw [Submodule.Quotient.eq]
  simp [sub_eq_zero]

/--
Verifies the full-space boundary case: when `U = ⊤`, every translate equals the zero translate.
-/
lemma quotient_top_eq_zero
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (v : V) :
    Submodule.Quotient.mk (p := (⊤ : Submodule F V)) v =
      Submodule.Quotient.mk (p := (⊤ : Submodule F V)) 0 := by
  rw [Submodule.Quotient.eq]
  trivial

/--
Establishes well-definedness of addition on the quotient space `V ⧸ U`: if two pairs of
representatives determine the same translates, then their sums determine the same translate.
-/
lemma quotient_add_well_defined
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V)
    (v₁ v₂ w₁ w₂ : V)
    (hv : Submodule.Quotient.mk (p := U) v₁ = Submodule.Quotient.mk (p := U) v₂)
    (hw : Submodule.Quotient.mk (p := U) w₁ = Submodule.Quotient.mk (p := U) w₂) :
    Submodule.Quotient.mk (p := U) (v₁ + w₁) =
      Submodule.Quotient.mk (p := U) (v₂ + w₂) := by
  -- Milestone 1: Translate equality gives membership of differences in `U`.
  have hv_mem : v₁ - v₂ ∈ U := (Submodule.Quotient.eq U).mp hv
  have hw_mem : w₁ - w₂ ∈ U := (Submodule.Quotient.eq U).mp hw
  -- Milestone 2: Closure of `U` under addition yields membership of the difference of sums.
  have h_sum_mem : (v₁ - v₂) + (w₁ - w₂) ∈ U := U.add_mem hv_mem hw_mem
  have h_diff_mem : (v₁ + w₁) - (v₂ + w₂) ∈ U := by
    rw [sub_add_eq_sub_add_sub]
    exact h_sum_mem
  -- Milestone 3: Apply the translate equality criterion.
  exact (Submodule.Quotient.eq U).mpr h_diff_mem

/--
Establishes well-definedness of scalar multiplication on the quotient space `V ⧸ U`: if two
representatives determine the same translate, then their scalar multiples determine the same
translate.
-/
lemma quotient_smul_well_defined
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V)
    (c : F)
    (v₁ v₂ : V)
    (hv : Submodule.Quotient.mk (p := U) v₁ = Submodule.Quotient.mk (p := U) v₂) :
    Submodule.Quotient.mk (p := U) (c • v₁) =
      Submodule.Quotient.mk (p := U) (c • v₂) := by
  -- Milestone 1: Translate equality gives `v₁ - v₂ ∈ U`.
  have hv_mem : v₁ - v₂ ∈ U := (Submodule.Quotient.eq U).mp hv
  -- Milestone 2: Closure of `U` under scalar multiplication yields `c • v₁ - c • v₂ ∈ U`.
  have h_smul_mem : c • (v₁ - v₂) ∈ U := U.smul_mem c hv_mem
  have h_diff_mem : c • v₁ - c • v₂ ∈ U := by
    rw [← smul_sub]
    exact h_smul_mem
  -- Milestone 3: Apply the translate equality criterion.
  exact (Submodule.Quotient.eq U).mpr h_diff_mem

/--
Verifies all six vector space axioms on the quotient space `V ⧸ U` for arbitrary translates
and scalars over a field `F`.
-/
theorem vector_space_structure_quotient
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V) :
    (∀ x y : V ⧸ U, x + y = y + x) ∧
    (∀ x y z : V ⧸ U, (x + y) + z = x + (y + z)) ∧
    (∀ (a b : F) (x : V ⧸ U), (a * b) • x = a • (b • x)) ∧
    (∀ x : V ⧸ U, x + (Submodule.Quotient.mk (p := U) 0) = x) ∧
    (∀ v : V,
      Submodule.Quotient.mk (p := U) v + Submodule.Quotient.mk (p := U) (-v) =
        Submodule.Quotient.mk (p := U) 0) ∧
    (∀ x : V ⧸ U, (1 : F) • x = x) ∧
    (∀ (a : F) (x y : V ⧸ U), a • (x + y) = a • x + a • y) ∧
    (∀ (a b : F) (x : V ⧸ U), (a + b) • x = a • x + b • x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Axiom 1: Commutativity of addition.
    intro x y
    exact add_comm x y
  · -- Axiom 2a: Associativity of addition.
    intro x y z
    exact add_assoc x y z
  · -- Axiom 2b: Associativity of scalar multiplication.
    intro a b x
    exact mul_smul a b x
  · -- Axiom 3: Additive identity.
    intro x
    exact add_zero x
  · -- Axiom 4: Additive inverse.
    intro v
    calc
      Submodule.Quotient.mk (p := U) v + Submodule.Quotient.mk (p := U) (-v)
          = Submodule.Quotient.mk (p := U) (v + (-v)) := rfl
      _ = Submodule.Quotient.mk (p := U) 0 := by rw [add_neg_cancel]
  · -- Axiom 5: Multiplicative identity.
    intro x
    exact one_smul F x
  · -- Axiom 6a: Vector distributivity.
    intro a x y
    exact smul_add a x y
  · -- Axiom 6b: Scalar distributivity.
    intro a b x
    exact add_smul a b x

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies the explicit non-degenerate witness `V = ℝ × ℝ`, `U = {(x, 0) : x ∈ ℝ}`, and
`v₁ = (0, 1)`, certifying that `v₁ + U ≠ 0 + U` and
`(v₁ + U) + (v₁ + U) = (0, 1 + 1) + U`.
-/
lemma vector_space_structure_quotient_witness :
    ∃ (U : Submodule ℝ (ℝ × ℝ)) (v₁ : ℝ × ℝ),
      Submodule.Quotient.mk (p := U) v₁ ≠ Submodule.Quotient.mk (p := U) 0 ∧
      Submodule.Quotient.mk (p := U) v₁ + Submodule.Quotient.mk (p := U) v₁ =
        Submodule.Quotient.mk (p := U) (0, (1 : ℝ) + 1) := by
  let U : Submodule ℝ (ℝ × ℝ) :=
    { carrier := { p : ℝ × ℝ | p.2 = 0 }
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Prod.snd_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq, Prod.smul_snd, smul_eq_mul] at ha ⊢
        rw [ha, mul_zero] }
  refine ⟨U, (0, 1), ?_, ?_⟩
  · intro h_eq
    have h_mem : ((0, 1) : ℝ × ℝ) - 0 ∈ U := (Submodule.Quotient.eq U).mp h_eq
    simp only [sub_zero, U, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at h_mem
    norm_num at h_mem
  · rw [← Submodule.Quotient.mk_add]
    simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.quotient_bot_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_bot_eq_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.quotient_top_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_top_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.quotient_add_well_defined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_add_well_defined

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.quotient_smul_well_defined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_smul_well_defined

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.vector_space_structure_quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_space_structure_quotient

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.vector_space_structure_quotient_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_space_structure_quotient_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5
