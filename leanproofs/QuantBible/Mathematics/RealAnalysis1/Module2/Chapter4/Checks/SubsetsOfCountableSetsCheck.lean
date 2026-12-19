import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.SubsetsOfCountableSets

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.SubsetsOfCountableSets
# Markdown Proof: [[Proof of the Subsets of Countable Sets]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the countability premise on `X` from
`subsets_of_countable_sets` admits `X = A = Set.univ : Set (ℕ → Bool)`, which
satisfies `A ⊆ X` yet is neither finite nor countably infinite by Cantor's
diagonal argument.
-/
lemma subsets_of_countable_sets_uncountable_counterexample :
    ∃ (X A : Set (ℕ → Bool)),
      A ⊆ X ∧
      ¬ (A.Finite ∨ Nonempty (ℕ ≃ A)) := by
  let U : Set (ℕ → Bool) := Set.univ
  refine ⟨U, U, Set.Subset.rfl, ?_⟩
  rintro (h_fin | ⟨⟨e⟩⟩)
  · -- `U` is infinite because `n ↦ (fun k => n == k)` injects `ℕ` into `U`.
    let inj : ℕ → ℕ → Bool := fun n k => decide (n = k)
    have h_inj : Function.Injective inj := by
      intro i j hij
      have h_at_i : inj i i = inj j i := congrFun hij i
      simp only [inj, decide_true] at h_at_i
      exact (of_decide_eq_true h_at_i.symm).symm
    have h_inf : U.Infinite := by
      refine Set.infinite_of_injective_forall_mem h_inj ?_
      intro n
      exact Set.mem_univ (inj n)
    exact h_inf h_fin
  · -- `U` is not countably infinite by Cantor's diagonalization.
    let diag : ℕ → Bool := fun n => !((e n).val n)
    let k : ℕ := e.symm ⟨diag, Set.mem_univ diag⟩
    have h_eq : (e k).val = diag := by
      have hk : e k = ⟨diag, Set.mem_univ diag⟩ := e.apply_symm_apply _
      exact congrArg Subtype.val hk
    have h_contra : (e k).val k = !((e k).val k) := by
      change (e k).val k = diag k
      rw [h_eq]
    cases hb : (e k).val k <;> rw [hb] at h_contra <;> cases h_contra

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {α : Type*}
    (X A : Set α)
    (h_countable : Nonempty (ℕ ≃ X))
    (h_sub : A ⊆ X) : True := by
  have _ := And.intro h_countable h_sub
  fail_if_success
    (have _ : ¬ (A.Finite ∨ Nonempty (ℕ ≃ A)) := by aesop)
  fail_if_success
    (have _ : ¬ (A.Finite ∨ Nonempty (ℕ ≃ A)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.subsets_of_countable_sets_uncountable_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subsets_of_countable_sets_uncountable_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks
