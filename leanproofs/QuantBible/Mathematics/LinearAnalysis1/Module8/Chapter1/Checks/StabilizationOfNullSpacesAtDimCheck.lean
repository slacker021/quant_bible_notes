import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.StabilizationOfNullSpacesAtDim

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
  .StabilizationOfNullSpacesAtDim
# Markdown Proof: [[Proof of Stabilization of Null Spaces at Ambient Dimension]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops finite-dimensionality and exhibits the left-shift operator on `ℕ → ℝ`,
-- whose null spaces form a strictly ascending chain that never stabilizes.
/--
Demonstrates that removing finite-dimensionality admits a linear operator on `ℕ → ℝ`
whose null spaces satisfy `ker (T ^ j) ≠ ker (T ^ (j + 1))` for every `j : ℕ`.
-/
lemma stabilization_of_null_spaces_at_dim_sensitivity_counterexample :
    ∃ (T : Module.End ℝ (ℕ → ℝ)),
      ∀ j : ℕ, LinearMap.ker (T ^ j) ≠ LinearMap.ker (T ^ (j + 1)) := by
  let T : Module.End ℝ (ℕ → ℝ) :=
    { toFun := fun f n => f (n + 1)
      map_add' := fun f g => by ext n; simp
      map_smul' := fun c f => by ext n; simp }
  have h_pow : ∀ (k : ℕ) (f : ℕ → ℝ) (n : ℕ), (T ^ k) f n = f (n + k) := by
    intro k
    induction k with
    | zero =>
      intro f n
      simp
    | succ k ih =>
      intro f n
      rw [pow_succ', mul_apply_eq_comp]
      change (T ^ k) f (n + 1) = f (n + (k + 1))
      rw [ih]
      congr 1
      omega
  refine ⟨T, ?_⟩
  intro j h_eq
  let e : ℕ → ℝ := fun n => if n = j then 1 else 0
  have h_in_succ : e ∈ LinearMap.ker (T ^ (j + 1)) := by
    rw [LinearMap.mem_ker]
    ext n
    rw [h_pow]
    simp only [e, Pi.zero_apply]
    have h_ne : n + (j + 1) ≠ j := by omega
    simp [h_ne]
  rw [← h_eq, LinearMap.mem_ker] at h_in_succ
  have h_eval := congr_fun h_in_succ 0
  rw [h_pow] at h_eval
  simp [e] at h_eval

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (∀ k : ℕ, Module.finrank 𝔽 V ≤ k →
        LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (Module.finrank 𝔽 V))) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ k : ℕ, Module.finrank 𝔽 V ≤ k →
        LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (Module.finrank 𝔽 V))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.stabilization_of_null_spaces_at_dim_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stabilization_of_null_spaces_at_dim_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
