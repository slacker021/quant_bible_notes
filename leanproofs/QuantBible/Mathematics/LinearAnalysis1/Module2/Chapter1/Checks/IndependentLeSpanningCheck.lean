import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.IndependentLeSpanning

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.IndependentLeSpanning
# Markdown Proof:
  [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_indep` and exhibits a concrete model in `ℝ²` where `w` spans `ℝ²` (`n = 2`)
-- yet `u` has length `m = 3 > 2 = n`.
/--
Demonstrates that removing the linear independence premise admits a concrete spanning list
of length `2` in `ℝ²` together with a linearly dependent list of length `3`, violating `m ≤ n`.
-/
lemma independent_le_spanning_sensitivity_counterexample :
    ∃ (u : Fin 3 → (Fin 2 → ℝ)) (w : Fin 2 → (Fin 2 → ℝ)),
      Submodule.span ℝ (Set.range w) = ⊤ ∧
      ¬ LinearIndependent ℝ u ∧
      ¬ (3 ≤ 2) := by
  let u : Fin 3 → (Fin 2 → ℝ) := fun _ j => if j = 0 then 1 else 0
  let w : Fin 2 → (Fin 2 → ℝ) := fun i j => if i = j then 1 else 0
  refine ⟨u, w, ?_, ?_, by norm_num⟩
  · refine top_unique ?_
    intro x _
    have hx : x = x 0 • w 0 + x 1 • w 1 := by
      ext i
      fin_cases i <;> simp [w]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · intro h_indep
    have h_eq : u 0 = u 1 := rfl
    have h_idx : (0 : Fin 3) = 1 := h_indep.injective h_eq
    omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ (m ≤ n)`.
example
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {m n : ℕ}
    (u : Fin m → V)
    (w : Fin n → V)
    (h_indep : LinearIndependent 𝕜 u)
    (h_span : Submodule.span 𝕜 (Set.range w) = ⊤) : True := by
  have _ := u
  have _ := w
  have _ := h_indep
  have _ := h_span
  fail_if_success
    (have _ : ¬ (m ≤ n) := by aesop)
  fail_if_success
    (have _ : ¬ (m ≤ n) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks.independent_le_spanning_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms independent_le_spanning_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks
