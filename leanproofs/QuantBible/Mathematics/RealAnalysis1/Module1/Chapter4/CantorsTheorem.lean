-- Zone 1: Targeted Imports
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Theorem: Cantor's Theorem
# Markdown Proof: [[Proof of Cantor's Theorem]]
# Primary Source: Georg Cantor, *Über eine elementare Frage der Mannigfaltigkeitslehre*,
  Jahresbericht der Deutschen Mathematiker-Vereinigung, Vol. 1, 1891, pp. 75–78;
  Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015, Chapter 1, Section 1.3
  (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  representing the power set `𝒫(X)` of a type `X` canonically as `Set X` and cardinality
  via `Cardinal.mk`. Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the singleton embedding `x ↦ {x}` from `X` into `Set X` is injective.
-/
private lemma singleton_injective {X : Type*} :
    Function.Injective (fun x : X => ({x} : Set X)) := by
  intro x₁ x₂ h_eq
  dsimp only at h_eq
  have h_mem : x₁ ∈ ({x₂} : Set X) := by
    rw [← h_eq]
    exact Set.mem_singleton x₁
  exact Set.mem_singleton_iff.mp h_mem

/--
Establishes via Cantor's diagonal construction that no mapping `g : X → Set X`
can be surjective.
-/
private lemma no_surjection_to_powerset {X : Type*} (g : X → Set X) :
    ¬ Function.Surjective g := by
  intro h_surj
  -- Define the diagonal subset `D = {x ∈ X | x ∉ g x}`.
  let D : Set X := {x : X | x ∉ g x}
  obtain ⟨d, h_gd⟩ := h_surj D
  -- Derive the contradiction `d ∈ D ↔ d ∉ D`.
  by_cases h_mem : d ∈ D
  · have h_not_gd : d ∉ g d := h_mem
    rw [h_gd] at h_not_gd
    exact h_not_gd h_mem
  · have h_not_gd : d ∉ g d := by
      rw [h_gd]
      exact h_mem
    have h_in_D : d ∈ D := h_not_gd
    exact h_mem h_in_D

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Cantor's Theorem: for every type `X`, the cardinality of `X` is
strictly less than the cardinality of its power set `Set X`.
-/
theorem cantors_theorem (X : Type*) :
    Cardinal.mk X < Cardinal.mk (Set X) := by
  -- Milestone 1: Establish weak cardinality dominance `|X| ≤ |𝒫(X)|` via `x ↦ {x}`.
  have h_le : Cardinal.mk X ≤ Cardinal.mk (Set X) :=
    Cardinal.mk_le_of_injective singleton_injective
  -- Milestone 2: Establish strict cardinality separation `|X| ≠ |𝒫(X)|`.
  have h_ne : Cardinal.mk X ≠ Cardinal.mk (Set X) := by
    intro h_eq
    obtain ⟨e⟩ := Cardinal.eq.mp h_eq
    exact no_surjection_to_powerset e e.surjective
  -- Milestone 3: Combine weak dominance and non-equality for strict dominance.
  exact lt_of_le_of_ne h_le h_ne

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that Cantor's Theorem is realized on the concrete non-empty type `Bool`
with two distinct elements.
-/
lemma cantors_theorem_witness :
    ∃ (X : Type),
      Cardinal.mk X < Cardinal.mk (Set X) ∧
      (∃ x₁ x₂ : X, x₁ ≠ x₂) := by
  refine ⟨Bool, cantors_theorem Bool, false, true, by decide⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.cantors_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cantors_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.cantors_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cantors_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
