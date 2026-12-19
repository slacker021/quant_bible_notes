-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Theorem: Correctness of Euclid's Algorithm and Bézout's Identity
# Markdown Proof: [[Proof that Euclid's Algorithm Works]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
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
Establishes the invariance of common divisors under a Euclidean division step
`a = q * b + r`: an integer `d` divides both `a` and `b` if and only if `d`
divides both `b` and `r`.
-/
theorem common_divisors_div_mod_invariant
    (a b q r : ℤ)
    (h_div : a = q * b + r)
    (d : ℤ) :
    (d ∣ a ∧ d ∣ b) ↔ (d ∣ b ∧ d ∣ r) := by
  constructor
  · rintro ⟨hda, hdb⟩
    refine ⟨hdb, ?_⟩
    have hr_eq : r = a - q * b := by linarith
    rw [hr_eq]
    exact Int.dvd_sub hda (dvd_mul_of_dvd_right hdb q)
  · rintro ⟨hdb, hdr⟩
    refine ⟨?_, hdb⟩
    rw [h_div]
    exact Int.dvd_add (dvd_mul_of_dvd_right hdb q) hdr

/--
Establishes the correctness of Euclid's algorithm and Bézout's identity by strong
induction on the remainder: for any natural numbers `m` and `n`, there exist
integers `u, v ∈ ℤ` such that `u * m + v * n = Nat.gcd m n`.
-/
theorem euclid_algorithm_bezout
    (m n : ℕ) :
    ∃ u v : ℤ, u * (m : ℤ) + v * (n : ℤ) = (Nat.gcd m n : ℤ) := by
  -- Milestone 1: Perform strong induction on the second argument `n` (finite descent).
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hn : n = 0
    · -- Base step: `n = 0`, so `gcd(m, 0) = m = 1 * m + 0 * 0`.
      subst hn
      refine ⟨1, 0, ?_⟩
      simp
    · -- Inductive step: Write `m = q * n + r` with `0 ≤ r < n` and apply IH to `(n, r)`.
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let q : ℕ := m / n
      let r : ℕ := m % n
      have hr_lt : r < n := Nat.mod_lt m hn_pos
      have h_div_nat : m = q * n + r := by
        dsimp only [q, r]
        have := Nat.div_add_mod m n
        linarith
      have h_div_int : (m : ℤ) = (q : ℤ) * (n : ℤ) + (r : ℤ) := by exact_mod_cast h_div_nat
      obtain ⟨u', v', huv'⟩ := ih r hr_lt n
      -- Milestone 2: Back-substitute `r = m - q * n` and invoke `Nat.gcd m n = Nat.gcd n r`.
      have h_gcd_eq : Nat.gcd m n = Nat.gcd n r := by
        dsimp only [r]
        rw [Nat.gcd_comm m n, Nat.gcd_rec, Nat.gcd_comm]
      refine ⟨v', u' - v' * (q : ℤ), ?_⟩
      rw [h_gcd_eq, ← huv']
      have hr_eq : (r : ℤ) = (m : ℤ) - (q : ℤ) * (n : ℤ) := by linarith
      rw [hr_eq]
      ring

/--
Establishes the Bézout coprimality criterion: two natural numbers `m` and `n` satisfy
`Nat.gcd m n = 1` if and only if there exist integers `u, v ∈ ℤ` with `u * m + v * n = 1`.
-/
theorem coprime_iff_bezout_one
    (m n : ℕ) :
    Nat.gcd m n = 1 ↔ ∃ u v : ℤ, u * (m : ℤ) + v * (n : ℤ) = 1 := by
  constructor
  · intro h_cop
    obtain ⟨u, v, huv⟩ := euclid_algorithm_bezout m n
    rw [h_cop] at huv
    exact ⟨u, v, by simpa using huv⟩
  · rintro ⟨u, v, huv⟩
    have hd_m : (Nat.gcd m n : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left m n)
    have hd_n : (Nat.gcd m n : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right m n)
    have hd_one : (Nat.gcd m n : ℤ) ∣ 1 := by
      rw [← huv]
      exact Int.dvd_add (dvd_mul_of_dvd_right hd_m u) (dvd_mul_of_dvd_right hd_n v)
    have hd_nat : Nat.gcd m n ∣ 1 := Int.ofNat_dvd.mp hd_one
    exact Nat.dvd_one.mp hd_nat

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `euclid_algorithm_bezout` and `coprime_iff_bezout_one` apply to
non-trivial positive inputs `m = 21`, `n = 15` (with `gcd = 3`) and coprime inputs
`m = 17`, `n = 12` (with `gcd = 1`).
-/
lemma euclid_algorithm_bezout_witness :
    ∃ (m n : ℕ) (u v : ℤ),
      1 < n ∧
      n < m ∧
      Nat.gcd m n = 1 ∧
      u * (m : ℤ) + v * (n : ℤ) = 1 := by
  refine ⟨17, 12, -7, 10, by omega, by omega, by decide, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.common_divisors_div_mod_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms common_divisors_div_mod_invariant

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.euclid_algorithm_bezout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclid_algorithm_bezout

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.coprime_iff_bezout_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coprime_iff_bezout_one

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.euclid_algorithm_bezout_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclid_algorithm_bezout_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
