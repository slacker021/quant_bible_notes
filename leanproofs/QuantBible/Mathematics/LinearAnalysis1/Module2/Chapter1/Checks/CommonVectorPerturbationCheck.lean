import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.CommonVectorPerturbation
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module2.Chapter1.CommonVectorPerturbation
# Markdown Proof: [[Proof of Common-Vector Perturbation Criterion for Linear Dependence]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing linear independence of `v` admits a concrete model in `ℝ²`
where `m ≥ 1` and the perturbed list `v i + w` is linearly dependent, yet `w` does not
lie in the span of `v`.
-/
lemma common_vector_perturbation_sensitivity_counterexample :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      1 ≤ (2 : ℕ) ∧
      ¬ LinearIndependent ℝ (fun i => v i + w) ∧
      w ∉ Submodule.span ℝ (Set.range v) := by
  let v : Fin 2 → Fin 2 → ℝ := fun _ => 0
  let w : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
  refine ⟨v, w, by norm_num, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    push Not
    refine ⟨fun i => if i = 0 then 1 else -1, ?_, 0, by norm_num⟩
    ext j
    match j with
    | ⟨0, _⟩ => simp [v, w, Fin.sum_univ_two]
    | ⟨1, _⟩ => simp [v, w, Fin.sum_univ_two]
  · intro hw
    have h_range : Set.range v = {0} := by
      ext x
      simp [v]
    rw [h_range, Submodule.span_zero_singleton, Submodule.mem_bot] at hw
    have := congr_fun hw 0
    norm_num [w] at this

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (hm : 1 ≤ m)
    (v : Fin m → V)
    (w : V)
    (h_indep : LinearIndependent F v)
    (h_dep : ¬ LinearIndependent F (fun i => v i + w)) : True := by
  have _ := hm
  have _ := h_indep
  have _ := h_dep
  fail_if_success
    (have _ : w ∉ Submodule.span F (Set.range v) := by aesop)
  fail_if_success
    (have _ : w ∉ Submodule.span F (Set.range v) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.Checks.common_vector_perturbation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms common_vector_perturbation_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module2.Chapter1.Checks
