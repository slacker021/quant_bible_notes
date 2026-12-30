import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.QRFactorization

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.QRFactorization
# Markdown Proof: [[Proof of QR Factorization]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

open scoped Matrix

/--
Demonstrates that removing the column linear-independence hypothesis admits a
concrete `2 × 2` real matrix `A = 0` that has no QR factorization with strictly
positive diagonal entries on `R`, because `Q * R = 0` with unitary `Q` forces
`R = 0`.
-/
lemma qr_factorization_sensitivity_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ),
      0 < 2 ∧
      ¬ (∃ Q R : Matrix (Fin 2) (Fin 2) ℝ,
        Q ∈ Matrix.unitaryGroup (Fin 2) ℝ ∧
        (∀ j k : Fin 2, k < j → R j k = 0) ∧
        (∀ k : Fin 2, ∃ r : ℝ, 0 < r ∧ R k k = r) ∧
        A = Q * R) := by
  refine ⟨0, by norm_num, ?_⟩
  rintro ⟨Q, R, h_unit, _, h_diag, h_eq⟩
  have h_Q_left : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp h_unit
  have h_R_zero : R = 0 := by
    calc
      R = 1 * R := (Matrix.one_mul R).symm
      _ = (Qᴴ * Q) * R := by rw [h_Q_left]
      _ = Qᴴ * (Q * R) := Matrix.mul_assoc _ _ _
      _ = Qᴴ * 0 := by rw [← h_eq]
      _ = 0 := Matrix.mul_zero Qᴴ
  obtain ⟨r, hr_pos, hr_eq⟩ := h_diag 0
  have h_00 : R 0 0 = 0 := by simp [h_R_zero]
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    (n : ℕ)
    (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (h_lin : LinearIndependent 𝕜 (fun k : Fin n => WithLp.toLp 2 (fun i : Fin n => A i k))) :
    True := by
  have _ := And.intro hn h_lin
  fail_if_success
    (have _ : ¬ (∃ Q R : Matrix (Fin n) (Fin n) 𝕜,
      Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧ A = Q * R) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ Q R : Matrix (Fin n) (Fin n) 𝕜,
      Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧ A = Q * R) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.qr_factorization_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qr_factorization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
