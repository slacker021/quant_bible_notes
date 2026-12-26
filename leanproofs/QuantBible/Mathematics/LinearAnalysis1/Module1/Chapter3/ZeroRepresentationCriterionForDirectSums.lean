-- Zone 1: Targeted Imports
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1 - Module 1 - Formal Vector Spaces
# Chapter: Chapter 3
# Target: Proposition: Zero-Representation Criterion for Direct Sums
# Markdown Proof: [[Proof of Zero-Representation Criterion for Direct Sums]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Proposition 1.44 (ISBN 978-3-031-41026-0)
# Signature Fidelity Note: The Markdown statement takes `𝔽 ∈ {ℝ, ℂ}` and a finite family of
  subspaces `V₁, …, Vₘ` of a vector space `V` over `𝔽`. The Lean signature generalizes `𝔽` to
  an arbitrary field `[Field F]` and models the family of subspaces canonically as
  `U : Fin m → Submodule F V`. The direct-sum property is expressed directly as uniqueness of
  representations `∑ k, v k = ∑ k, u k → ∀ k, v k = u k`, mirroring the Markdown proof 1-to-1.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module1.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a finite sum of subspaces `U₁, …, Uₘ` of a vector space `V` over a field `F`
is a direct sum (every sum representation is unique) if and only if the only representation of
`0_V` as a sum of vectors from `U₁, …, Uₘ` is the trivial one in which every summand is `0_V`.
-/
theorem zero_representation_criterion_for_direct_sums
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (U : Fin m → Submodule F V) :
    (∀ (v u : ∀ k : Fin m, U k),
        (∑ k : Fin m, (v k : V)) = (∑ k : Fin m, (u k : V)) →
        ∀ k : Fin m, (v k : V) = (u k : V)) ↔
      (∀ (w : ∀ k : Fin m, U k),
        (∑ k : Fin m, (w k : V)) = 0 →
        ∀ k : Fin m, (w k : V) = 0) := by
  constructor
  · -- Forward Direction: Assume every element has a unique representation as a sum from U₁, …, Uₘ.
    intro h_uniq w h_zero k
    -- Milestone 1: Exhibit the trivial zero representation 0 = 0 + ⋯ + 0 with 0 ∈ Uₖ.
    let z : ∀ j : Fin m, U j := fun _ => 0
    have h_z_sum : (∑ j : Fin m, (z j : V)) = 0 := by
      simp [z]
    -- Milestone 2: Equate the two representations of 0 and invoke uniqueness.
    have h_eq : (∑ j : Fin m, (w j : V)) = (∑ j : Fin m, (z j : V)) := by
      calc
        (∑ j : Fin m, (w j : V)) = 0 := h_zero
        _ = (∑ j : Fin m, (z j : V)) := h_z_sum.symm
    exact h_uniq w z h_eq k
  · -- Converse Direction: Assume the only representation of 0 is the trivial zero sum.
    intro h_zero_crit v u h_sum k
    -- Milestone 3: Form the difference vector wₖ = vₖ - uₖ ∈ Uₖ.
    let w : ∀ j : Fin m, U j := fun j => v j - u j
    -- Milestone 4: Show that the sum of differences equals 0.
    have h_w_sum : (∑ j : Fin m, (w j : V)) = 0 := by
      calc
        (∑ j : Fin m, (w j : V))
            = ∑ j : Fin m, ((v j : V) - (u j : V)) := by
                rfl
        _ = (∑ j : Fin m, (v j : V)) - (∑ j : Fin m, (u j : V)) := by
                rw [Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr h_sum
    -- Milestone 5: Apply the zero-representation hypothesis to obtain vₖ - uₖ = 0.
    have h_diff_zero : (v k : V) - (u k : V) = 0 := h_zero_crit w h_w_sum k
    -- Milestone 6: Conclude vₖ = uₖ by adding uₖ to both sides.
    exact sub_eq_zero.mp h_diff_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses and conclusion of `zero_representation_criterion_for_direct_sums`
are jointly satisfied by the non-degenerate coordinate decomposition of `ℝ²` into its two axes
`V₁ = {(x, 0) : x ∈ ℝ}` and `V₂ = {(0, y) : y ∈ ℝ}`.
-/
lemma zero_representation_criterion_for_direct_sums_witness :
    ∃ (U : Fin 2 → Submodule ℝ (Fin 2 → ℝ)),
      (∀ (w : ∀ k : Fin 2, U k),
        (∑ k : Fin 2, (w k : Fin 2 → ℝ)) = 0 →
        ∀ k : Fin 2, (w k : Fin 2 → ℝ) = 0) ∧
      (U 0 ≠ ⊥ ∧ U 1 ≠ ⊥) := by
  let V₁ : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {p | p 1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a 1 = 0 at ha
        change b 1 = 0 at hb
        change a 1 + b 1 = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        change a 1 = 0 at ha
        change c * a 1 = 0
        rw [ha, mul_zero] }
  let V₂ : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {p | p 0 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a 0 = 0 at ha
        change b 0 = 0 at hb
        change a 0 + b 0 = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        change a 0 = 0 at ha
        change c * a 0 = 0
        rw [ha, mul_zero] }
  let U : Fin 2 → Submodule ℝ (Fin 2 → ℝ) := ![V₁, V₂]
  refine ⟨U, ?_, ?_, ?_⟩
  · intro w h_sum k
    have h0 : (w 0 : Fin 2 → ℝ) 1 = 0 := (w 0).property
    have h1 : (w 1 : Fin 2 → ℝ) 0 = 0 := (w 1).property
    have h_sum0 : (w 0 : Fin 2 → ℝ) 0 + (w 1 : Fin 2 → ℝ) 0 = 0 := by
      have := congr_fun h_sum 0
      simpa [Fin.sum_univ_two] using this
    have h_sum1 : (w 0 : Fin 2 → ℝ) 1 + (w 1 : Fin 2 → ℝ) 1 = 0 := by
      have := congr_fun h_sum 1
      simpa [Fin.sum_univ_two] using this
    fin_cases k
    · ext i
      fin_cases i
      · simpa [h1] using h_sum0
      · exact h0
    · ext i
      fin_cases i
      · exact h1
      · simpa [h0] using h_sum1
  · intro h_bot
    have h_mem : (![1, 0] : Fin 2 → ℝ) ∈ U 0 := rfl
    rw [h_bot, Submodule.mem_bot] at h_mem
    have := congr_fun h_mem 0
    norm_num at this
  · intro h_bot
    have h_mem : (![0, 1] : Fin 2 → ℝ) ∈ U 1 := rfl
    rw [h_bot, Submodule.mem_bot] at h_mem
    have := congr_fun h_mem 1
    norm_num at this

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.zero_representation_criterion_for_direct_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_representation_criterion_for_direct_sums

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.zero_representation_criterion_for_direct_sums_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_representation_criterion_for_direct_sums_witness

end QuantBible.LinearAnalysis1.Module1.Chapter3
