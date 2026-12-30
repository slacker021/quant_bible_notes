import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.GeneralizedEigenspaceDecomposition

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.GeneralizedEigenspaceDecomposition
# Markdown Proof: [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping algebraic closure (passing from `ℂ` to `ℝ`) admits a
-- finite-dimensional linear operator (a 90-degree rotation on `ℝ²`) with no real
-- eigenvalues, so the generalized eigenspace decomposition over its eigenvalues fails
-- to span `ℝ²`.
/--
Demonstrates that over `ℝ` instead of `ℂ`, the 90-degree rotation on `Fin 2 → ℝ`
possesses no real eigenvalues, so the supremum of its generalized eigenspaces over
all real eigenvalues is `⊥ ≠ ⊤`.
-/
lemma generalized_eigenspace_decomposition_real_counterexample :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)),
      (∀ lam : ℝ, ¬ T.HasEigenvalue lam) ∧
      (⨆ lam : {lam : ℝ // T.HasEigenvalue lam}, T.maxGenEigenspace (lam : ℝ)) ≠ ⊤ := by
  let R : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x => ![-x 1, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  have h_no_eig : ∀ lam : ℝ, ¬ R.HasEigenvalue lam := by
    intro lam h_eig
    rw [Module.End.hasEigenvalue_iff] at h_eig
    apply h_eig
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have h0 : -v 1 = lam * v 0 := by
      have := congrArg (fun w => w 0) hv
      simpa [R] using this
    have h1 : v 0 = lam * v 1 := by
      have := congrArg (fun w => w 1) hv
      simpa [R] using this
    have hv1 : v 1 = 0 := by
      have hsq : (lam ^ 2 + 1) * v 1 = 0 := by
        calc
          (lam ^ 2 + 1) * v 1 = lam * (lam * v 1) + v 1 := by ring
          _ = lam * v 0 + v 1 := by rw [← h1]
          _ = 0 := by linarith [h0]
      have hpos : 0 < lam ^ 2 + 1 := by positivity
      exact (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hpos)
    have hv0 : v 0 = 0 := by
      rw [h1, hv1, mul_zero]
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  refine ⟨R, h_no_eig, ?_⟩
  have h_sup_bot :
      (⨆ lam : {lam : ℝ // R.HasEigenvalue lam}, R.maxGenEigenspace (lam : ℝ)) = ⊥ := by
    apply le_antisymm _ bot_le
    apply iSup_le
    intro lam
    exact False.elim (h_no_eig lam.val lam.property)
  rw [h_sup_bot]
  intro h_eq
  have h_mem : (![1, 0] : Fin 2 → ℝ) ∈ (⊤ : Submodule ℝ (Fin 2 → ℝ)) := Submodule.mem_top
  rw [← h_eq, Submodule.mem_bot] at h_mem
  have h0 := congrArg (fun w => w 0) h_mem
  norm_num at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (∃ s : Finset ℂ,
      (∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam) ∧
      Module.finrank ℂ V = ∑ lam ∈ s, Module.finrank ℂ (T.maxGenEigenspace lam)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ s : Finset ℂ,
      (∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam) ∧
      Module.finrank ℂ V = ∑ lam ∈ s, Module.finrank ℂ (T.maxGenEigenspace lam)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.generalized_eigenspace_decomposition_real_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_decomposition_real_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
