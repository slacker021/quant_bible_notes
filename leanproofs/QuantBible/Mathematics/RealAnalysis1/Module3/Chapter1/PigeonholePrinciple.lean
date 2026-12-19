-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Their Limits
# Target: Theorem: The Pigeonhole Principle
# Markdown Proof: [[Proof of the Pigeonhole Principle]]
# Signature Fidelity Note: Models `m ≥ n + 1` objects mapped into `n ≥ 1` boxes via
  `f : Fin m → Fin n`, proving the existence of distinct `a, b : Fin m` with `f a = f b`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes the Pigeonhole Principle: if `m ≥ n + 1` objects are mapped into `n ≥ 1` boxes,
then some box contains at least two distinct objects.
-/
theorem pigeonhole_principle
    {m n : ℕ}
    (hn : 1 ≤ n)
    (hm : n + 1 ≤ m)
    (f : Fin m → Fin n) :
    ∃ a b : Fin m, a ≠ b ∧ f a = f b := by
  have _ := hn
  by_contra h
  push Not at h
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact h a b hne hab
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `pigeonhole_principle` are jointly satisfiable
by a non-trivial instance (`m = 3`, `n = 2`, `f : Fin 3 → Fin 2`).
-/
lemma pigeonhole_principle_witness :
    ∃ (m n : ℕ) (hn : 1 ≤ n) (hm : n + 1 ≤ m) (f : Fin m → Fin n),
      hn = hn ∧ hm = hm ∧ f = f ∧ (∃ a b : Fin m, a ≠ b ∧ f a = f b) := by
  refine ⟨3, 2, by omega, by omega, fun i => ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩, rfl, rfl, rfl, ?_⟩
  exact pigeonhole_principle (by omega) (by omega) _

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.pigeonhole_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pigeonhole_principle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.pigeonhole_principle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pigeonhole_principle_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
