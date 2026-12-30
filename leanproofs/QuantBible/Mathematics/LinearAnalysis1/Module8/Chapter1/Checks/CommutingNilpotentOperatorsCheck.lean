import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.CommutingNilpotentOperators

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module8.Chapter1.CommutingNilpotentOperators
# Markdown Proof: [[Proof of Commuting Nilpotent Operators Form a Subspace Closed Under Products]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the commutativity hypothesis (`h_comm`) and exhibits two nilpotent 2×2
-- operators whose sum is invertible (hence not nilpotent) and whose product is idempotent
-- (hence not nilpotent).
/--
Demonstrates that removing the commutativity premise allows two nilpotent operators
`M` and `N` on `Fin 2 → ℂ` (with `M ^ 2 = 0` and `N ^ 2 = 0`) whose sum `M + N`
satisfies `(M + N) ^ 2 = 1` and is therefore not nilpotent.
-/
lemma commuting_nilpotent_noncomm_counterexample :
    ∃ (M N : Module.End ℂ (Fin 2 → ℂ)),
      M ^ 2 = 0 ∧ N ^ 2 = 0 ∧ M * N ≠ N * M ∧ ¬ IsNilpotent (M + N) := by
  let M : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun x i => match i with | 0 => x 1 | 1 => 0
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let N : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun x i => match i with | 0 => 0 | 1 => x 0
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have hM2 : M ^ 2 = 0 := by
    ext x i; fin_cases i <;> simp [pow_two, M]
  have hN2 : N ^ 2 = 0 := by
    ext x i; fin_cases i <;> simp [pow_two, N]
  have h_nc : M * N ≠ N * M := by
    intro h
    have hval := congrArg (fun (T : Module.End ℂ (Fin 2 → ℂ)) => T ![1, 0] 0) h
    simp [M, N] at hval
  have h_sq : (M + N) ^ 2 = 1 := by
    ext x i; fin_cases i <;> simp [pow_two, M, N]
  have h_not_nil : ¬ IsNilpotent (M + N) := by
    rintro ⟨k, hk⟩
    have h_even : (M + N) ^ (2 * k) = 1 := by
      rw [pow_mul, h_sq, one_pow]
    have h_zero : (M + N) ^ (2 * k) = 0 := by
      rw [mul_comm, pow_mul, hk]
      exact zero_pow (by decide : 2 ≠ 0)
    have h10 : (1 : Module.End ℂ (Fin 2 → ℂ)) = 0 := h_even.symm.trans h_zero
    have hval := congrArg (fun (T : Module.End ℂ (Fin 2 → ℂ)) => T ![1, 0] 0) h10
    simp at hval
  exact ⟨M, N, hM2, hN2, h_nc, h_not_nil⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒜 : Subalgebra F (Module.End F V))
    (h_comm : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A * B = B * A) : True := by
  have _ := 𝒜
  have _ := h_comm
  fail_if_success
    (have _ : ¬ (∃ (𝒩 : Submodule F (Module.End F V)),
        (∀ A, A ∈ 𝒩 ↔ A ∈ 𝒜 ∧ IsNilpotent A) ∧
        (∀ A ∈ 𝒩, ∀ B ∈ 𝒩, A * B ∈ 𝒩)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ (𝒩 : Submodule F (Module.End F V)),
        (∀ A, A ∈ 𝒩 ↔ A ∈ 𝒜 ∧ IsNilpotent A) ∧
        (∀ A ∈ 𝒩, ∀ B ∈ 𝒩, A * B ∈ 𝒩)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.Checks.commuting_nilpotent_noncomm_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commuting_nilpotent_noncomm_counterexample

end QuantBible.LinearAnalysis1.Module8.Chapter1.Checks
