import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter5.SubspaceInvarianceUnderCommutingOperators

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module5.Chapter5.SubspaceInvarianceUnderCommutingOperators
# Markdown Proof: [[Proof of Subspace Invariance under Commuting Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that without commutativity, `T` need not preserve an eigenspace of `S`.
-/
lemma subspace_invariance_sensitivity_counterexample :
    ∃ (S T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (μ : ℚ),
      S * T ≠ T * S ∧
      ¬ (∀ v ∈ Module.End.eigenspace S μ, T v ∈ Module.End.eigenspace S μ) := by
  let S : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v 0, 0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v 1, v 0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  refine ⟨S, T, 1, ?_, ?_⟩
  · intro h_comm
    have h_val := congr_arg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) => f ![1, 0] 1) h_comm
    norm_num [S, T] at h_val
  · intro h_inv
    have he1 : (![1, 0] : Fin 2 → ℚ) ∈ Module.End.eigenspace S 1 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [S]
    have hTe1 := h_inv ![1, 0] he1
    rw [Module.End.mem_eigenspace_iff] at hTe1
    have h_val := congr_fun hTe1 1
    simp [S, T] at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S T : V →ₗ[F] V} (h_comm : S * T = T * S) (μ : F) : True := by
  have _ := h_comm
  have _ := μ
  fail_if_success
    (have _ : ¬ (∀ v ∈ Module.End.eigenspace S μ, T v ∈ Module.End.eigenspace S μ) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.Checks.subspace_invariance_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_invariance_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter5.Checks
