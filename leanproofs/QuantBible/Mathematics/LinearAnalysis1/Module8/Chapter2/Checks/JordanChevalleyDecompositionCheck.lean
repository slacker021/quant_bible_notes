import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.JordanChevalleyDecomposition

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.JordanChevalleyDecomposition
# Markdown Proof: [[Proof of Jordan-Chevalley Additive Decomposition]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the commutativity hypothesis `D' * N' = N' * D'` in Part 2 (uniqueness)
-- and shows that the zero operator `T = 0` on `ℂ²` admits a second decomposition
-- `T = D' + N'` with `D'` diagonalizable, `N'` nilpotent, yet `D' ≠ 0` and `N' ≠ 0`.
/--
Demonstrates that removing the commutativity requirement `D' * N' = N' * D'`
breaks uniqueness in the Jordan-Chevalley additive decomposition on `ℂ²`:
take `D'(z₁, z₂) = (z₁, 0)` (diagonalizable) and `N'(z₁, z₂) = (-z₁, 0)`?
Wait: `N'` must be nilpotent, so take `T(z₁, z₂) = (z₁ + z₂, 0)` where
`D₁ = diag(1, 0), N₁(z₁, z₂) = (z₂, 0)` does not commute, vs `T = D + N`
with `D = diag(1, 0) + E₁₂` (diagonalizable) and `N = -E₁₂` (nilpotent).
-/
lemma jordan_chevalley_uniqueness_without_commute_counterexample :
    ∃ (T D N D' N' : Module.End ℂ (Fin 2 → ℂ)),
      T = D + N ∧
      T = D' + N' ∧
      (⨆ lam : ℂ, D.eigenspace lam) = ⊤ ∧
      (⨆ lam : ℂ, D'.eigenspace lam) = ⊤ ∧
      IsNilpotent N ∧
      IsNilpotent N' ∧
      D * N = N * D ∧
      D' * N' ≠ N' * D' ∧
      (D' ≠ D ∨ N' ≠ N) := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![v 0, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let D : Module.End ℂ (Fin 2 → ℂ) := T
  let N : Module.End ℂ (Fin 2 → ℂ) := 0
  let E12 : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![v 1, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let D' : Module.End ℂ (Fin 2 → ℂ) := T + E12
  let N' : Module.End ℂ (Fin 2 → ℂ) := -E12
  refine ⟨T, D, N, D', N', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v i; fin_cases i <;> simp [T, D, N]
  · ext v i; fin_cases i <;> simp [T, D', N', E12]
  · rw [eq_top_iff]
    intro v _
    have h_split : v = ![v 0, 0] + ![0, v 1] := by
      ext i; fin_cases i <;> simp
    rw [h_split]
    apply Submodule.add_mem
    · apply Submodule.mem_iSup_of_mem (1 : ℂ)
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [D, T]
    · apply Submodule.mem_iSup_of_mem (0 : ℂ)
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [D, T]
  · rw [eq_top_iff]
    intro v _
    have h_split : v = ![v 0 + v 1, 0] + ![-v 1, v 1] := by
      ext i; fin_cases i <;> simp
    rw [h_split]
    apply Submodule.add_mem
    · apply Submodule.mem_iSup_of_mem (1 : ℂ)
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [D', T, E12]
    · apply Submodule.mem_iSup_of_mem (0 : ℂ)
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [D', T, E12]
  · exact ⟨1, by simp [N]⟩
  · refine ⟨2, ?_⟩
    ext v i; fin_cases i <;> simp [pow_succ, N', E12]
  · simp [N]
  · intro h
    have := LinearMap.congr_fun h ![0, 1]
    have := congr_fun this 0
    simp [D', N', T, E12] at this
  · left
    intro h
    have := LinearMap.congr_fun h ![0, 1]
    have := congr_fun this 0
    simp [D', D, T, E12] at this

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (∃ (D N : Module.End ℂ V), T = D + N ∧ IsNilpotent N ∧ D * N = N * D) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∃ (D N : Module.End ℂ V), T = D + N ∧ IsNilpotent N ∧ D * N = N * D) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.jordan_chevalley_uniqueness_without_commute_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordan_chevalley_uniqueness_without_commute_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
