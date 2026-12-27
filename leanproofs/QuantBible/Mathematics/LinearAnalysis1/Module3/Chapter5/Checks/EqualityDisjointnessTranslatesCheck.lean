import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.EqualityDisjointnessTranslates

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter5.EqualityDisjointnessTranslates
# Markdown Proof: [[Proof of Equality and Disjointness Criterion for Translates]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that for a concrete proper subspace `U` of `ℝ × ℝ`, distinct vectors
`v` and `w` with `v - w ∉ U` produce strictly disjoint translates, confirming that
the difference-membership condition is non-vacuous and discriminative.
-/
lemma equality_disjointness_translates_separation_counterexample :
    ∃ (U : Submodule ℝ (ℝ × ℝ)) (v w : ℝ × ℝ),
      v - w ∉ U ∧
      ¬ ({z : ℝ × ℝ | ∃ u ∈ U, z = v + u} ∩ {z : ℝ × ℝ | ∃ u ∈ U, z = w + u}).Nonempty := by
  let U : Submodule ℝ (ℝ × ℝ) :=
    { carrier := {p | p.1 = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a.1 + b.1 = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro c a ha
        change c * a.1 = 0
        rw [ha, mul_zero] }
  let v : ℝ × ℝ := (1, 0)
  let w : ℝ × ℝ := (0, 0)
  have h_not_mem : v - w ∉ U := by
    intro h
    change (1 : ℝ) - 0 = 0 at h
    norm_num at h
  have h_equiv := equality_disjointness_translates U v w
  have h_disjoint :
      ¬ ({z : ℝ × ℝ | ∃ u ∈ U, z = v + u} ∩ {z : ℝ × ℝ | ∃ u ∈ U, z = w + u}).Nonempty := by
    intro h_inter
    exact h_not_mem (h_equiv.2.2.mp h_inter)
  exact ⟨U, v, w, h_not_mem, h_disjoint⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U : Submodule 𝔽 V)
    (v w : V) : True := by
  have _ := (U, v, w)
  fail_if_success
    (have _ : ¬ (v - w ∈ U ↔
      {z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ u ∈ U, z = w + u}) := by aesop)
  fail_if_success
    (have _ : ¬ (v - w ∈ U ↔
      {z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ u ∈ U, z = w + u}) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.Checks.equality_disjointness_translates_separation_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_disjointness_translates_separation_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter5.Checks
