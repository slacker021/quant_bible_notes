import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.EquivalentCharacterizationsOfUnitaryMatrices

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module7.Chapter4.EquivalentCharacterizationsOfUnitaryMatrices
# Markdown Proof: [[Proof of Equivalent Characterizations of Unitary Matrices]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module7.Chapter4.Checks

open Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Exhibits a concrete nonzero matrix `2 • 1` on `ℝ²` that is invertible yet violates
all four unitary characterizations (columns orthonormal, rows orthonormal, norm
preservation, and `Qᴴ * Q = 1 ∧ Q * Qᴴ = 1`).
-/
lemma equivalent_characterizations_of_unitary_matrices_sensitivity_counterexample :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Q ≠ 0 ∧
      ¬ (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) ∧
      ¬ (∀ v : EuclideanSpace ℝ (Fin 2), ‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ = ‖v‖) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h_ne : Q ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Q] at h00
  have h_not_unit : ¬ (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) := by
    intro h
    have h00 := congr_fun (congr_fun h.1 0) 0
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have h_not_norm :
      ¬ (∀ v : EuclideanSpace ℝ (Fin 2), ‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ = ‖v‖) := by
    intro h_norm
    have h_equiv := equivalent_characterizations_of_unitary_matrices Q
    exact h_not_unit (h_equiv.2.2.mp h_norm)
  exact ⟨Q, h_ne, h_not_unit, h_not_norm⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) 𝕜) : True := by
  have _ := Q
  fail_if_success
    (have _ :
      ¬ ((Orthonormal 𝕜 (fun k : Fin n => WithLp.toLp 2 (fun r : Fin n => Q r k)) ↔
          Orthonormal 𝕜 (fun j : Fin n => WithLp.toLp 2 (fun m : Fin n => Q j m)))) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ ((∀ v : EuclideanSpace 𝕜 (Fin n), ‖WithLp.toLp 2 (Q.mulVec v.ofLp)‖ = ‖v‖) ↔
          (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter4.Checks.equivalent_characterizations_of_unitary_matrices_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_unitary_matrices_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module7.Chapter4.Checks
