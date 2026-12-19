-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.FundamentalTheoremOfArithmetic

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Lemma: Euclid's Lemma and Coprime Specialization
# Markdown Proof: [[Proof of Euclid's Lemma]]
# Primary Source: Euclid, *Elements*, Book VII, Proposition 30;
  V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes Euclid's Lemma: if a prime `p` divides the product `a * b` of two integers,
then `p` divides `a` or `p` divides `b`.
-/
theorem euclids_lemma
    (p : ℕ)
    (a b : ℤ)
    (hp : Nat.Prime p)
    (h_dvd : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  -- Case 1: `p ∣ a`.
  by_cases h_pa : (p : ℤ) ∣ a
  · exact Or.inl h_pa
  -- Case 2: `p ∤ a`, whence `Int.gcd p a = 1` and Gauss's lemma yields `p ∣ b`.
  · right
    have h_coprime : Int.gcd (p : ℤ) a = 1 := by
      have h_dvd_p : Int.gcd (p : ℤ) a ∣ p := Int.ofNat_dvd.mp (Int.gcd_dvd_left (p : ℤ) a)
      rcases hp.eq_one_or_self_of_dvd _ h_dvd_p with h1 | h_eq
      · exact h1
      · exfalso
        have h_dvd_a : (Int.gcd (p : ℤ) a : ℤ) ∣ a := Int.gcd_dvd_right (p : ℤ) a
        rw [h_eq] at h_dvd_a
        exact h_pa h_dvd_a
    have h_p_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact gauss_lemma_divisibility (p : ℤ) a b h_p_ne h_dvd h_coprime

/--
Establishes the coprime specialization of Euclid's Lemma: if `a` and `b` are coprime
integers and a prime `p` divides `a * b`, then `p` divides exactly one of `a` or `b`.
-/
theorem euclids_lemma_coprime_xor
    (p : ℕ)
    (a b : ℤ)
    (hp : Nat.Prime p)
    (h_coprime : Int.gcd a b = 1)
    (h_dvd : (p : ℤ) ∣ a * b) :
    ((p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b) ∨ ((p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ a) := by
  have h_not_both : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
    rintro ⟨h_pa, h_pb⟩
    have h_dvd_gcd : p ∣ Int.gcd a b := Int.dvd_gcd h_pa h_pb
    rw [h_coprime] at h_dvd_gcd
    exact hp.not_dvd_one h_dvd_gcd
  rcases euclids_lemma p a b hp h_dvd with h_pa | h_pb
  · exact Or.inl ⟨h_pa, fun h_pb => h_not_both ⟨h_pa, h_pb⟩⟩
  · exact Or.inr ⟨h_pb, fun h_pa => h_not_both ⟨h_pa, h_pb⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `euclids_lemma` and `euclids_lemma_coprime_xor`
are jointly satisfiable by non-trivial coprime integers.
-/
lemma euclids_lemma_witness :
    ∃ (p : ℕ) (a b : ℤ),
      Nat.Prime p ∧
      Int.gcd a b = 1 ∧
      (p : ℤ) ∣ a * b ∧
      a ≠ 1 ∧ b ≠ 1 := by
  refine ⟨3, 2, 9, Nat.prime_three, ?_, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
  decide

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.euclids_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclids_lemma

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.euclids_lemma_coprime_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclids_lemma_coprime_xor

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.euclids_lemma_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclids_lemma_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
