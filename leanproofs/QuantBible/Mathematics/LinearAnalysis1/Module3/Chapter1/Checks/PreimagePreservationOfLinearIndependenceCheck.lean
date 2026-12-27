import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.PreimagePreservationOfLinearIndependence

import Mathlib.Tactic.Linarith

/-!
# Audit File for: PreimagePreservationOfLinearIndependence
# Markdown Proof: [[Proof of Preimage Preservation of Linear Independence under Linear Maps]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the linear independence hypothesis on `T ∘ v` admits a
concrete linear map and pair of vectors in `Fin 3 → ℝ` that are not linearly independent.
-/
lemma preimage_preservation_of_linear_independence_sensitivity_counterexample :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → (Fin 3 → ℝ)),
      ¬ LinearIndependent ℝ (T ∘ v) ∧
      ¬ LinearIndependent ℝ v := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else x 1
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  let v : Fin 2 → (Fin 3 → ℝ) :=
    fun _ j => if j = 0 then 1 else 0
  have h_not_indep : ¬ LinearIndependent ℝ v := by
    intro h_indep
    have h_sum : ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else -1) • v i = 0 := by
      ext j
      simp [Fin.sum_univ_two, v]
    have h0 :=
      Fintype.linearIndependent_iff.mp h_indep (fun i => if i = 0 then (1 : ℝ) else -1) h_sum 0
    norm_num at h0
  have h_not_mapped_indep : ¬ LinearIndependent ℝ (T ∘ v) := by
    intro h_mapped
    exact h_not_indep (preimage_preservation_of_linear_independence T 2 v h_mapped)
  exact ⟨T, v, h_not_mapped_indep, h_not_indep⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 V W : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [AddCommGroup W]
    [Module 𝔽 W]
    (T : V →ₗ[𝔽] W)
    (m : ℕ)
    (v : Fin m → V)
    (h_lin_indep : LinearIndependent 𝔽 (T ∘ v)) : True := by
  have _ := (T, m, v)
  have _ := h_lin_indep
  fail_if_success
    (have _ : ¬ LinearIndependent 𝔽 v := by aesop)
  fail_if_success
    (have _ : ¬ LinearIndependent 𝔽 v := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.Checks.preimage_preservation_of_linear_independence_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preimage_preservation_of_linear_independence_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter1.Checks
