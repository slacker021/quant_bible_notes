import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.LinearIndependenceOfGeneralizedEigenvectors

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.LinearIndependenceOfGeneralizedEigenvectors
# Markdown Proof: [[Proof of Linear Independence of Generalized Eigenvectors for Distinct
  Eigenvalues]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the distinct-eigenvalues premise (`Function.Injective μ`) and exhibits two
-- nonzero eigenvectors for the same eigenvalue that are linearly dependent.
/--
Demonstrates that removing the distinct-eigenvalues hypothesis allows a concrete
family of nonzero generalized eigenvectors on `ℝ²` to be linearly dependent.
-/
lemma distinct_eigenvalues_sensitivity_counterexample :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (μ : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ)),
      (∀ k : Fin 2, v k ∈ genEigenspace T (μ k)) ∧
      (∀ k : Fin 2, v k ≠ 0) ∧
      ¬ LinearIndependent ℝ v := by
  let T : Module.End ℝ (Fin 2 → ℝ) := 1
  let μ : Fin 2 → ℝ := fun _ => 1
  let v : Fin 2 → (Fin 2 → ℝ) := fun _ => Pi.single 0 1
  have h_mem : ∀ k : Fin 2, v k ∈ genEigenspace T (μ k) := by
    intro k
    rw [mem_genEigenspace_iff]
    refine ⟨1, le_rfl, ?_⟩
    simp [T, μ, v]
  have h_ne : ∀ k : Fin 2, v k ≠ 0 := by
    intro k h0
    have := congr_fun h0 0
    simp [v] at this
  have h_dep : ¬ LinearIndependent ℝ v := by
    intro h_li
    have h_eq : (1 : ℝ) • v 0 + (-1 : ℝ) • v 1 = 0 := by
      simp [v]
    have h_sum : ∑ k : Fin 2, (![1, -1] : Fin 2 → ℝ) k • v k = 0 := by
      simpa [Fin.sum_univ_two] using h_eq
    have h_zero := (Fintype.linearIndependent_iff.mp h_li) ![1, -1] h_sum 0
    norm_num at h_zero
  exact ⟨T, μ, v, h_mem, h_ne, h_dep⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (m : ℕ)
    (μ : Fin m → F)
    (h_distinct : Function.Injective μ)
    (v : Fin m → V)
    (h_mem : ∀ k : Fin m, v k ∈ genEigenspace T (μ k))
    (h_ne_zero : ∀ k : Fin m, v k ≠ 0) : True := by
  have _ := (T, m, μ, v)
  have _ := h_distinct
  have _ := h_mem
  have _ := h_ne_zero
  fail_if_success
    (have _ : ¬ LinearIndependent F v := by aesop)
  fail_if_success
    (have _ : ¬ LinearIndependent F v := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.distinct_eigenvalues_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distinct_eigenvalues_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
