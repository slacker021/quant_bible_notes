import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.NilpotentChainBasisDecomposition

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.NilpotentChainBasisDecomposition
# Markdown Proof: [[Proof of Nilpotent Chain Basis Decomposition]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the nilpotency hypothesis `IsNilpotent N` admits a concrete
endomorphism on `Fin 1 → ℝ` (the identity map) for which no nilpotent chain basis decomposition
exists because `N ^ k w = 0` forces `w = 0`.
-/
lemma nilpotent_chain_basis_decomposition_sensitivity_counterexample :
    ∃ (N : Module.End ℝ (Fin 1 → ℝ)),
      ¬ IsNilpotent N ∧
      ¬ (∃ (q : ℕ) (k : Fin q → ℕ) (w : Fin q → (Fin 1 → ℝ)),
          (1 ≤ Module.finrank ℝ (Fin 1 → ℝ) → 1 ≤ q) ∧
          (∀ i, w i ≠ 0) ∧
          (∀ i, (N ^ k i) (w i) = 0)) := by
  refine ⟨LinearMap.id, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    have := congr_arg (fun f : Module.End ℝ (Fin 1 → ℝ) => f (fun _ => 1) 0) hm
    simp at this
  · rintro ⟨q, k, w, hq, hw_ne, hw_kill⟩
    have hq_pos : 1 ≤ q := hq (by simp)
    let i0 : Fin q := ⟨0, hq_pos⟩
    apply hw_ne i0
    simpa using hw_kill i0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (N : Module.End 𝔽 V)
    (h_nil : IsNilpotent N) : True := by
  have _ := N
  have _ := h_nil
  fail_if_success
    (have _ : ¬ (∃ q : ℕ, 1 ≤ Module.finrank 𝔽 V → 1 ≤ q) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ q : ℕ, 1 ≤ Module.finrank 𝔽 V → 1 ≤ q) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.Checks.nilpotent_chain_basis_decomposition_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilpotent_chain_basis_decomposition_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module8.Chapter3.Checks
