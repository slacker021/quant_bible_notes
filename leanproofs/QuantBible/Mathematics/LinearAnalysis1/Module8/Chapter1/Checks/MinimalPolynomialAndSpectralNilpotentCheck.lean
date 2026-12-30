import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.MinimalPolynomialAndSpectralNilpotent

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.MinimalPolynomialAndSpectralNilpotent
# Markdown Proof:
  [[Proof of Minimal Polynomial and Spectral Characterization of Nilpotent Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

open Polynomial Module.End

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the minimality condition on `m` in Proposition 1 admits
a concrete nonzero nilpotent operator `N` on `ℂ × ℂ` with `N ^ 3 = 0` whose minimal
polynomial is `X ^ 2`, not `X ^ 3`.
-/
lemma proposition_1_sensitivity_counterexample :
    ∃ (N : Module.End ℂ (ℂ × ℂ)) (m : ℕ),
      1 ≤ m ∧
      N ^ m = 0 ∧
      minpoly ℂ N ≠ (X : ℂ[X]) ^ m := by
  let N : Module.End ℂ (ℂ × ℂ) :=
    { toFun := fun p => (p.2, 0)
      map_add' := fun p q => by simp
      map_smul' := fun c p => by simp }
  have h_N_ne : N ≠ 0 := by
    intro h_zero
    have h_app : N (0, 1) = 0 := by simp [h_zero]
    simp [N] at h_app
  have h_N_sq : N ^ 2 = 0 := by
    apply LinearMap.ext
    intro p
    simp [pow_two, N]
  have h_min : ∀ j : ℕ, 1 ≤ j → j < 2 → N ^ j ≠ 0 := by
    intro j h_ge h_lt
    have h_j : j = 1 := by omega
    rw [h_j, pow_one]
    exact h_N_ne
  have h_mp : minpoly ℂ N = (X : ℂ[X]) ^ 2 :=
    (proposition_1_minpoly_nilpotent_iff N 2 (by norm_num)).mp ⟨h_N_sq, h_min⟩
  have h_N_cube : N ^ 3 = 0 := by
    have h_eq : (3 : ℕ) = 2 + 1 := by norm_num
    rw [h_eq, pow_succ, h_N_sq, zero_mul]
  refine ⟨N, 3, by norm_num, h_N_cube, ?_⟩
  rw [h_mp]
  intro h_eq
  have h_deg := congrArg natDegree h_eq
  simp only [natDegree_X_pow] at h_deg
  norm_num at h_deg

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    (N : Module.End F V)
    (m : ℕ)
    (h_m : 1 ≤ m) : True := by
  let _ := N
  let _ := m
  let _ := h_m
  fail_if_success
    (have _ :
        ¬ ((N ^ m = 0 ∧ ∀ j : ℕ, 1 ≤ j → j < m → N ^ j ≠ 0) ↔
            minpoly F N = (X : F[X]) ^ m) := by aesop)
  fail_if_success
    (have _ :
        ¬ ((N ^ m = 0 ∧ ∀ j : ℕ, 1 ≤ j → j < m → N ^ j ≠ 0) ↔
            minpoly F N = (X : F[X]) ^ m) := by linarith)
  trivial

example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (N : Module.End ℂ V) : True := by
  have _ := N
  fail_if_success
    (have _ : ¬ (IsNilpotent N ↔ {μ : ℂ | HasEigenvalue N μ} = {0}) := by aesop)
  fail_if_success
    (have _ : ¬ (IsNilpotent N ↔ {μ : ℂ | HasEigenvalue N μ} = {0}) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.proposition_1_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
