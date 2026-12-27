import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.SquareMatrixRankAndInjectivityEquiv

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
# Module: SquareMatrixRankAndInjectivityEquiv
# Markdown Proof: [[Proof of Square-Matrix Rank and Injectivity Equivalences]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that a non-injective operator on `Fin 2 → ℝ` fails all five
-- equivalent conditions simultaneously (here the zero operator is neither injective
-- nor has linearly independent columns).
/--
Demonstrates that without injectivity of `T`, the columns of its matrix
representation need not be linearly independent.
-/
lemma square_matrix_rank_non_injective_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      ¬ Function.Injective T ∧
      ¬ LinearIndependent ℝ
        (fun k j : Fin 2 =>
          (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) T) j k) := by
  refine ⟨0, ?_, ?_⟩
  · intro h_inj
    have h_eq : (0 : Fin 2 → ℝ) = Pi.single 0 1 := h_inj (by simp)
    have h0 := congr_fun h_eq 0
    simp at h0
  · intro h_li
    have h_zero := Fintype.linearIndependent_iff.mp h_li (fun _ => (1 : ℝ)) (by
      ext j
      simp [LinearMap.toMatrix]) 0
    exact one_ne_zero h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ}
    (hn : 0 < n)
    (u v : Module.Basis (Fin n) 𝔽 V)
    (T : V →ₗ[𝔽] V) : True := by
  have _ := hn
  have _ := u
  have _ := v
  have _ := T
  fail_if_success
    (have _ : ¬ (Function.Injective T ↔
      LinearIndependent 𝔽 (fun k j : Fin n => (LinearMap.toMatrix u v T) j k)) := by aesop)
  fail_if_success
    (have _ : ¬ (Function.Injective T ↔
      LinearIndependent 𝔽 (fun k j : Fin n => (LinearMap.toMatrix u v T) j k)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks.square_matrix_rank_non_injective_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms square_matrix_rank_non_injective_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks
