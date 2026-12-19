-- Zone 1: Targeted Imports
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.InferiorAndSuperiorPartialLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

/-- Sensitivity counterexample: For `x n = (-1)^n`, we have `limInfReal x = -1 < 1 = limSupReal x`,
so `x` has two distinct partial limits (`-1` and `1`) and therefore neither is an ordinary limit. -/
theorem alternating_sequence_liminf_lt_limsup :
    let x : ℕ → ℝ := fun n => (-1 : ℝ) ^ n
    limInfReal x = -1 ∧ limSupReal x = 1 ∧ limInfReal x < limSupReal x ∧
    ¬ ∃ A : ℝ, ConvergesTo x A := by
  intro x
  have hm : ∀ n, (-1 : ℝ) ≤ x n := fun n => by
    dsimp [x]
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow]; norm_num
    · rw [h.neg_one_pow]
  have hM : ∀ n, x n ≤ (1 : ℝ) := fun n => by
    dsimp [x]
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow]
    · rw [h.neg_one_pow]; norm_num
  have h_even_sub : IsPartialLimit x 1 := by
    refine ⟨fun k => 2 * k, fun a b hab => by dsimp only; omega, ?_⟩
    intro ε hε
    refine ⟨0, fun k _ => ?_⟩
    have : x (2 * k) = 1 := by
      dsimp [x]
      rw [(even_two_mul k).neg_one_pow]
    dsimp only
    rw [this]
    simpa using hε
  have h_odd_sub : IsPartialLimit x (-1) := by
    refine ⟨fun k => 2 * k + 1, fun a b hab => by dsimp only; omega, ?_⟩
    intro ε hε
    refine ⟨0, fun k _ => ?_⟩
    have : x (2 * k + 1) = -1 := by
      dsimp [x]
      rw [(odd_two_mul_add_one k).neg_one_pow]
    dsimp only
    rw [this]
    simpa using hε
  have h_sup_le : limSupReal x ≤ 1 := by
    apply csInf_le
    · refine ⟨-1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact le_trans (hm n) (by
        have hn : x n ≤ tailSup x n :=
          le_csSup ⟨1, by rintro _ ⟨k, rfl⟩; exact hM (n + k)⟩ ⟨0, by simp⟩
        exact hn)
    · refine ⟨0, ?_⟩
      apply le_antisymm
      · apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨k, rfl⟩
        exact hM (0 + k)
      · exact le_csSup ⟨1, by rintro _ ⟨k, rfl⟩; exact hM (0 + k)⟩ ⟨0, by simp [x]⟩
  have h_sup_ge : 1 ≤ limSupReal x :=
    partial_limit_le_limSupReal x (-1) 1 1 hm hM h_even_sub
  have h_sup : limSupReal x = 1 := le_antisymm h_sup_le h_sup_ge
  have h_inf_ge : -1 ≤ limInfReal x := by
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hn : tailInf x n ≤ x n :=
        csInf_le ⟨-1, by rintro _ ⟨k, rfl⟩; exact hm (n + k)⟩ ⟨0, by simp⟩
      exact le_trans hn (hM n)
    · refine ⟨0, ?_⟩
      apply le_antisymm
      · exact csInf_le ⟨-1, by rintro _ ⟨k, rfl⟩; exact hm (0 + k)⟩ ⟨1, by simp [x]⟩
      · apply le_csInf (Set.range_nonempty _)
        rintro _ ⟨k, rfl⟩
        exact hm (0 + k)
  have h_inf_le : limInfReal x ≤ -1 :=
    limInfReal_le_partial_limit x (-1) 1 (-1) hm hM h_odd_sub
  have h_inf : limInfReal x = -1 := le_antisymm h_inf_le h_inf_ge
  refine ⟨h_inf, h_sup, by linarith, ?_⟩
  rintro ⟨A, hA⟩
  rcases hA (1 : ℝ) (by norm_num) with ⟨N, hN⟩
  have h_even := abs_lt.mp (hN (2 * (N + 1)) (by omega))
  have h_odd := abs_lt.mp (hN (2 * (N + 1) + 1) (by omega))
  have he : x (2 * (N + 1)) = 1 := by
    dsimp [x]; rw [(even_two_mul (N + 1)).neg_one_pow]
  have ho : x (2 * (N + 1) + 1) = -1 := by
    dsimp [x]; rw [(odd_two_mul_add_one (N + 1)).neg_one_pow]
  rw [he] at h_even
  rw [ho] at h_odd
  linarith

/-- Smoke test: `limSupReal` is not equal to `limInfReal` for `x n = (-1)^n`. -/
example : True := by
  fail_if_success
    have h : limInfReal (fun n => (-1 : ℝ) ^ n) = limSupReal (fun n => (-1 : ℝ) ^ n) := by
      rfl
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.alternating_sequence_liminf_lt_limsup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alternating_sequence_liminf_lt_limsup

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
