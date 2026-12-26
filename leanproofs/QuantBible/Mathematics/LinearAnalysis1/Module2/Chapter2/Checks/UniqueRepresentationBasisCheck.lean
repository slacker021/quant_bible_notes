import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.UniqueRepresentationBasis

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.UniqueRepresentationBasis
# Markdown Proof: [[Proof of the Unique Representation Criterion for a Basis]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping linear independence allows a spanning list in `ℝ²`
(`![![1, 0], ![0, 1], ![1, 1]]`) to violate uniqueness of representation.
-/
lemma spanning_without_independence_not_unique_repr :
    let v : Fin 3 → (Fin 2 → ℝ) := ![![1, 0], ![0, 1], ![1, 1]]
    Submodule.span ℝ (Set.range v) = ⊤ ∧
      ¬ (∀ x : Fin 2 → ℝ, ∃! a : Fin 3 → ℝ, ∑ i : Fin 3, a i • v i = x) := by
  let v : Fin 3 → (Fin 2 → ℝ) := ![![1, 0], ![0, 1], ![1, 1]]
  refine ⟨?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨![x 0, x 1, 0], ?_⟩
    funext j
    fin_cases j <;> simp [v, Fin.sum_univ_three]
  · intro h_uniq
    rcases h_uniq ![1, 1] with ⟨c, _, hc_uniq⟩
    have h1 : ∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i • v i = ![1, 1] := by
      funext j
      fin_cases j <;> simp [v, Fin.sum_univ_three]
    have h2 : ∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i • v i = ![1, 1] := by
      funext j
      fin_cases j <;> simp [v, Fin.sum_univ_three]
    have h_eq : (![1, 1, 0] : Fin 3 → ℝ) = ![0, 0, 1] :=
      (hc_uniq _ h1).trans (hc_uniq _ h2).symm
    have h0 := congrFun h_eq 0
    norm_num at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (_v : Fin 2 → (Fin 2 → ℝ)) : True := by
  fail_if_success
    have : ¬ ((LinearIndependent ℝ _v ∧ Submodule.span ℝ (Set.range _v) = ⊤) ↔
      ∀ x : Fin 2 → ℝ, ∃! a : Fin 2 → ℝ, ∑ i : Fin 2, a i • _v i = x) := by
      linarith
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks.spanning_without_independence_not_unique_repr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spanning_without_independence_not_unique_repr

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks
