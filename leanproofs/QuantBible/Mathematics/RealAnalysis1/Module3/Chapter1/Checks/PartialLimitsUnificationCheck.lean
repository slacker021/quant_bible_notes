-- Sensitivity & Audit Check for PartialLimitsUnification
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.PartialLimitsUnification
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

private def altSeq (n : ℕ) : ℝ := (-1 : ℝ) ^ n

private lemma altSeq_even_conv : ConvergesTo (fun k => altSeq (2 * k)) 1 := by
  intro ε hε
  refine ⟨0, fun k _ => ?_⟩
  have h : altSeq (2 * k) = 1 := by
    dsimp [altSeq]
    exact (even_two_mul k).neg_one_pow
  dsimp only
  rw [h, sub_self, abs_zero]
  exact hε

private lemma altSeq_odd_conv : ConvergesTo (fun k => altSeq (2 * k + 1)) (-1) := by
  intro ε hε
  refine ⟨0, fun k _ => ?_⟩
  have h : altSeq (2 * k + 1) = -1 := by
    dsimp [altSeq]
    exact (odd_two_mul_add_one k).neg_one_pow
  dsimp only
  rw [h, sub_self, abs_zero]
  exact hε

private lemma altSeq_lower : ∀ n, (-1 : ℝ) ≤ altSeq n := fun n => by
  dsimp [altSeq]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]; norm_num
  · rw [h.neg_one_pow]

private lemma altSeq_upper : ∀ n, altSeq n ≤ (1 : ℝ) := fun n => by
  dsimp [altSeq]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]
  · rw [h.neg_one_pow]; norm_num

/-- Sensitivity counterexample: `x n = (-1)^n` satisfies `limInfReal x = -1`,
`limSupReal x = 1`, `limInfReal x ≠ limSupReal x`, and fails to converge to any `A : ℝ`. -/
theorem altSeq_diverges_with_distinct_limInf_limSup :
    limInfReal altSeq = -1 ∧
    limSupReal altSeq = 1 ∧
    limInfReal altSeq ≠ limSupReal altSeq ∧
    ∀ A : ℝ, ¬ ConvergesTo altSeq A := by
  have h_even_pl : IsPartialLimit altSeq 1 :=
    ⟨fun k => 2 * k, fun a b hab => by dsimp; omega, altSeq_even_conv⟩
  have h_odd_pl : IsPartialLimit altSeq (-1) :=
    ⟨fun k => 2 * k + 1, fun a b hab => by dsimp; omega, altSeq_odd_conv⟩
  have h_sup_ge : (1 : ℝ) ≤ limSupReal altSeq :=
    partial_limit_le_limSupReal altSeq (-1) 1 1 altSeq_lower altSeq_upper h_even_pl
  have h_inf_le : limInfReal altSeq ≤ (-1 : ℝ) :=
    limInfReal_le_partial_limit altSeq (-1) 1 (-1) altSeq_lower altSeq_upper h_odd_pl
  have h_sup_le : limSupReal altSeq ≤ (1 : ℝ) := by
    have hbdd : BddBelow (Set.range (tailSup altSeq)) :=
      ⟨-1, by
        rintro _ ⟨n, rfl⟩
        have hba : BddAbove (Set.range fun k => altSeq (n + k)) :=
          ⟨1, by rintro _ ⟨k, rfl⟩; exact altSeq_upper (n + k)⟩
        exact le_trans (altSeq_lower n) (le_csSup hba ⟨0, by simp⟩)⟩
    have h0 : tailSup altSeq 0 ≤ (1 : ℝ) :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact altSeq_upper (0 + k))
    exact le_trans (csInf_le hbdd ⟨0, rfl⟩) h0
  have h_inf_ge : (-1 : ℝ) ≤ limInfReal altSeq := by
    have hbdd : BddAbove (Set.range (tailInf altSeq)) :=
      ⟨1, by
        rintro _ ⟨n, rfl⟩
        have hbb : BddBelow (Set.range fun k => altSeq (n + k)) :=
          ⟨-1, by rintro _ ⟨k, rfl⟩; exact altSeq_lower (n + k)⟩
        exact le_trans (csInf_le hbb ⟨0, by simp⟩) (altSeq_upper n)⟩
    have h0 : (-1 : ℝ) ≤ tailInf altSeq 0 :=
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact altSeq_lower (0 + k))
    exact le_trans h0 (le_csSup hbdd ⟨0, rfl⟩)
  have hinf : limInfReal altSeq = -1 := le_antisymm h_inf_le h_inf_ge
  have hsup : limSupReal altSeq = 1 := le_antisymm h_sup_le h_sup_ge
  have hne : limInfReal altSeq ≠ limSupReal altSeq := by
    rw [hinf, hsup]; norm_num
  have hdiv : ∀ A : ℝ, ¬ ConvergesTo altSeq A := by
    intro A hconv
    have h := (convergence_iff_limInf_eq_limSup altSeq (-1) 1 A altSeq_lower altSeq_upper).mp hconv
    exact hne (h.1.trans h.2.symm)
  exact ⟨hinf, hsup, hne, hdiv⟩

-- Smoke test: `(-1)^n` cannot converge to `1`.
example : True := by
  fail_if_success (have : ConvergesTo altSeq 1 := by aesop)
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.altSeq_diverges_with_distinct_limInf_limSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms altSeq_diverges_with_distinct_limInf_limSup

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
