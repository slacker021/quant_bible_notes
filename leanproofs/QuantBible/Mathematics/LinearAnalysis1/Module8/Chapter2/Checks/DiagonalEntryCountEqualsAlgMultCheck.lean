import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.DiagonalEntryCountEqualsAlgMult

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.DiagonalEntryCountEqualsAlgMult
# Markdown Proof: [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals
  Algebraic Multiplicity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the upper-triangular premise `h_upper` and exhibits the matrix `[[0, 1], [1, 0]]`,
-- which has eigenvalues `1` and `-1` (so algebraic multiplicity of `1` is `1`), while the
-- diagonal entry count of `1` is `0`.
/--
Demonstrates that removing the upper-triangular hypothesis allows a linear operator
on `ℂ²` whose diagonal entry count at `1` differs from its algebraic multiplicity at `1`.
-/
lemma diagonal_entry_count_equals_alg_mult_sensitivity_counterexample :
    ∃ (T : Module.End ℂ (Fin 2 → ℂ))
      (b : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ))
      (μ : ℂ),
      Module.finrank ℂ (T.maxGenEigenspace μ) ≠
        (Finset.univ.filter (fun k : Fin 2 => LinearMap.toMatrix b b T k k = μ)).card := by
  let b : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) := Pi.basisFun ℂ (Fin 2)
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![1, 0]]
  let T : Module.End ℂ (Fin 2 → ℂ) := Matrix.toLin b b A
  have h_mat : LinearMap.toMatrix b b T = A := LinearMap.toMatrix_toLin b b A
  refine ⟨T, b, 1, ?_⟩
  have h_diag_zero :
      (Finset.univ.filter (fun k : Fin 2 => LinearMap.toMatrix b b T k k = (1 : ℂ))).card = 0 := by
    rw [h_mat]
    simp [A]
  have h_eig_pos : 0 < Module.finrank ℂ (T.maxGenEigenspace 1) := by
    have h_mem : (![1, 1] : Fin 2 → ℂ) ∈ T.maxGenEigenspace 1 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      ext i
      have h_lin : T ![1, 1] = ![1, 1] := by
        have h_eq : T = A.mulVecLin := by
          simp [T, b, Matrix.toLin_eq_toLin']
        rw [h_eq, Matrix.mulVecLin_apply]
        ext j
        fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [pow_one, LinearMap.sub_apply, one_smul, Module.End.one_apply, h_lin, sub_self, Pi.zero_apply]
    have h_ne : (![1, 1] : Fin 2 → ℂ) ≠ 0 := by
      intro h
      have h0 := congr_fun h 0
      simp at h0
    have h_nontrivial : Nontrivial (T.maxGenEigenspace 1) :=
      ⟨⟨⟨![1, 1], h_mem⟩, 0, by intro h; exact h_ne (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  rw [h_diag_zero]
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ}
    (T : Module.End ℂ V)
    (b : Module.Basis (Fin n) ℂ V)
    (h_upper : ∀ i j : Fin n, j < i → LinearMap.toMatrix b b T i j = 0)
    (μ : ℂ) : True := by
  have _ := T
  have _ := b
  have _ := h_upper
  have _ := μ
  fail_if_success
    (have _ : Module.finrank ℂ (T.maxGenEigenspace μ) ≠
        (Finset.univ.filter (fun k : Fin n => LinearMap.toMatrix b b T k k = μ)).card := by aesop)
  fail_if_success
    (have _ : Module.finrank ℂ (T.maxGenEigenspace μ) ≠
        (Finset.univ.filter (fun k : Fin n => LinearMap.toMatrix b b T k k = μ)).card := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.diagonal_entry_count_equals_alg_mult_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonal_entry_count_equals_alg_mult_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
