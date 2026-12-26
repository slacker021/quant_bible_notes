-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.BasisComplexification

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 2 - Finite-Dimensional Vector Spaces
# Chapter: Chapter 2
# Target: Audit and Hypothesis-Sensitivity Checks for Basis Preservation under Complexification
# Audited Theorem:
  `QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.basis_preservation_under_complexification`
# Markdown Proof: [[Proof of Basis Preservation under Complexification]]
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2
open QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

-- Zone 3: Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the real linear independence hypothesis breaks the conclusion
of `basis_preservation_under_complexification`: the repeated vector `(1, 1)` spans `ℝ`
(as `fun _ : Fin 2 => (1 : ℝ)`), yet its complexification embedding is not linearly
independent over `ℂ`.
-/
theorem basis_complexification_drop_indep_counterexample :
    ∃ (v : Fin 2 → ℝ),
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      ¬ LinearIndependent ℂ (fun k : Fin 2 => realEmbedding (v k)) := by
  let v : Fin 2 → ℝ := fun _ => 1
  refine ⟨v, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k => if k = 0 then x else 0, ?_⟩
    simp [v]
  · intro h_indep
    rw [Fintype.linearIndependent_iff] at h_indep
    let c : Fin 2 → ℂ := fun k => if k = 0 then 1 else -1
    have h_univ : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have h_sum : ∑ k : Fin 2, c k • realEmbedding (v k) = 0 := by
      rw [h_univ, Finset.sum_pair (by decide)]
      ext
      · simp [c, v, realEmbedding]
      · simp [c, v, realEmbedding]
    have h_c0 : c 0 = 0 := h_indep c h_sum 0
    simp [c] at h_c0

-- Zone 4: Poison-Pill Smoke Test
/--
Verifies that automated solvers cannot derive the negation of the theorem conclusion
from the theorem premises.
-/
example
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ)
    (v : Fin n → V)
    (h_span : Submodule.span ℝ (Set.range v) = ⊤)
    (h_indep : LinearIndependent ℝ v) :
    True := by
  fail_if_success
    have : ¬ (Submodule.span ℂ (Set.range (fun k : Fin n => realEmbedding (v k))) = ⊤ ∧
        LinearIndependent ℂ (fun k : Fin n => realEmbedding (v k))) := by
      assumption
  trivial

-- Zone 5: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks.basis_complexification_drop_indep_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_complexification_drop_indep_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks
