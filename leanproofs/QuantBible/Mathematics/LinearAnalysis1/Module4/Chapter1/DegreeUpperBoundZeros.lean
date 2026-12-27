-- Zone 1: Targeted Imports
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ComputeDegree

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 4 - Polynomials / Chapter 1
# Target: Degree Upper Bound on Polynomial Zeros
# Markdown Proof: [[Proof of Degree Upper Bound on Polynomial Zeros]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 4 (978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from ℝ and ℂ to an arbitrary field `F` via Mathlib's canonical `Polynomial F`,
  `Polynomial.natDegree`, `Polynomial.eval`, and `Polynomial.roots`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[DecidableEq F]` (for `toFinset`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

variable {F : Type*} [Field F]

-- Zone 5: Primary Target Theorems

/--
For any polynomial `p` over a field `F` of positive degree `m ≥ 1`, any finite set `s` of
distinct roots of `p` has cardinality at most `m`.
-/
theorem card_roots_finset_le_natDegree
    (p : Polynomial F)
    (m : ℕ)
    (h_deg : p.natDegree = m)
    (h_pos : 1 ≤ m)
    (s : Finset F)
    (h_roots : ∀ x ∈ s, p.eval x = 0) :
    s.card ≤ m := by
  classical
  have h_ne : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at h_deg
    omega
  have h_sub : s ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots h_ne]
    exact h_roots x hx
  calc
    s.card ≤ p.roots.toFinset.card := Finset.card_le_card h_sub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := card_roots' p
    _ = m := h_deg

/--
For any polynomial `p` over a field `F` of positive degree `m ≥ 1`, the finite set of
distinct roots `p.roots.toFinset` has cardinality at most `m`.
-/
theorem roots_toFinset_card_le_natDegree
    [DecidableEq F]
    (p : Polynomial F)
    (m : ℕ)
    (h_deg : p.natDegree = m)
    (h_pos : 1 ≤ m) :
    p.roots.toFinset.card ≤ m := by
  have h_ne : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at h_deg
    omega
  exact card_roots_finset_le_natDegree p m h_deg h_pos p.roots.toFinset fun x hx => by
    rw [Multiset.mem_toFinset, mem_roots h_ne] at hx
    exact hx

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the degree upper bound theorem is instantiated by the non-degenerate witness
`p(X) = X^2 - 1` over `ℚ` with degree `m = 2` and distinct roots `{1, -1}`.
-/
lemma degree_upper_bound_zeros_witness :
    ∃ (p : Polynomial ℚ) (s : Finset ℚ),
      p.natDegree = 2 ∧
      (1 : ℕ) ≤ 2 ∧
      (∀ x ∈ s, p.eval x = 0) ∧
      s.card = 2 ∧
      s.card ≤ 2 := by
  refine ⟨X ^ 2 - 1, {1, -1}, ?_, by omega, ?_, ?_, ?_⟩
  · compute_degree!
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  · decide
  · exact card_roots_finset_le_natDegree (X ^ 2 - 1 : Polynomial ℚ) 2
      (by compute_degree!) (by omega) {1, -1} fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.card_roots_finset_le_natDegree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_roots_finset_le_natDegree

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.roots_toFinset_card_le_natDegree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roots_toFinset_card_le_natDegree

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.degree_upper_bound_zeros_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_upper_bound_zeros_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
