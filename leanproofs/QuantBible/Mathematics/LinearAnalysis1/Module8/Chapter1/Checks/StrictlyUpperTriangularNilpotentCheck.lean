import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.StrictlyUpperTriangularNilpotent

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.StrictlyUpperTriangularNilpotent
# Markdown Proof: [[Proof of Strictly Upper-Triangular Matrix Representation of a Nilpotent
  Operator]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that a non-nilpotent operator on a positive-dimensional space
-- admits no basis in which its matrix is strictly upper triangular.
/--
Exhibits the identity operator on `Fin 2 → ℝ`, which is not nilpotent and therefore
cannot be represented by a strictly upper-triangular matrix in any basis.
-/
lemma strictly_upper_triangular_nilpotent_sensitivity_counterexample :
    ∃ (N : Module.End ℝ (Fin 2 → ℝ)),
      0 < Module.finrank ℝ (Fin 2 → ℝ) ∧
      ¬ IsNilpotent N ∧
      ¬ (∃ b : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ),
          ∀ j r : Fin (Module.finrank ℝ (Fin 2 → ℝ)),
            r ≤ j → LinearMap.toMatrix b b N j r = 0) := by
  let N : Module.End ℝ (Fin 2 → ℝ) := LinearMap.id
  have h_dim_pos : 0 < Module.finrank ℝ (Fin 2 → ℝ) := by
    norm_num [Module.finrank_fin_fun]
  have h_not_nilp : ¬ IsNilpotent N := by
    rintro ⟨m, hm⟩
    have h_id : N ^ m = LinearMap.id := by
      change (1 : Module.End ℝ (Fin 2 → ℝ)) ^ m = 1
      exact one_pow m
    rw [h_id] at hm
    have h_app := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![1, 0] 0) hm
    norm_num at h_app
  have h_not_mat :
      ¬ (∃ b : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ),
          ∀ j r : Fin (Module.finrank ℝ (Fin 2 → ℝ)),
            r ≤ j → LinearMap.toMatrix b b N j r = 0) := by
    intro h_mat
    exact h_not_nilp ((strictly_upper_triangular_nilpotent_tfae N h_dim_pos).1.mpr h_mat)
  exact ⟨N, h_dim_pos, h_not_nilp, h_not_mat⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (N : Module.End F V)
    (h_dim_pos : 0 < Module.finrank F V) : True := by
  have _ := N
  have _ := h_dim_pos
  fail_if_success
    (have _ : ¬ (IsNilpotent N ↔
      ∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ j r : Fin (Module.finrank F V), r ≤ j → LinearMap.toMatrix b b N j r = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (IsNilpotent N ↔
      ∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ j r : Fin (Module.finrank F V), r ≤ j → LinearMap.toMatrix b b N j r = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.strictly_upper_triangular_nilpotent_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strictly_upper_triangular_nilpotent_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
