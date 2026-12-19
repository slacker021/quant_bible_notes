-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Lemmas 1–2 and Theorem 1: Fundamental Theorem of Arithmetic
# Markdown Proof: [[Proof of the Fundamental Theorem of Arithmetic]]
# Primary Source: Euclid, *Elements*, Book VII, Propositions 30–32, and Book IX,
  Proposition 14; V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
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

section Lemma1

/--
Establishes Gauss's divisibility lemma: if `m ≠ 0`, `m ∣ a * b`, and `Int.gcd m a = 1`,
then `m ∣ b`.
-/
theorem gauss_lemma_divisibility
    (m a b : ℤ)
    (h_ne : m ≠ 0)
    (h_dvd : m ∣ a * b)
    (h_coprime : Int.gcd m a = 1) :
    m ∣ b := by
  have _ := h_ne
  -- Milestone 1: Obtain Bézout coefficients `u₀ * m + v₀ * a = 1`.
  have h_bezout : (1 : ℤ) = m * Int.gcdA m a + a * Int.gcdB m a := by
    have h_eq := Int.gcd_eq_gcd_ab m a
    rw [h_coprime] at h_eq
    simpa using h_eq
  -- Milestone 2: Substitute `a * b = m * k` after multiplying by `b`.
  rcases h_dvd with ⟨k, hk⟩
  refine ⟨Int.gcdA m a * b + Int.gcdB m a * k, ?_⟩
  calc
    b = 1 * b := by ring
    _ = (m * Int.gcdA m a + a * Int.gcdB m a) * b := by rw [← h_bezout]
    _ = m * (Int.gcdA m a * b) + Int.gcdB m a * (a * b) := by ring
    _ = m * (Int.gcdA m a * b) + Int.gcdB m a * (m * k) := by rw [hk]
    _ = m * (Int.gcdA m a * b + Int.gcdB m a * k) := by ring

/--
Certifies that the premises of `gauss_lemma_divisibility` are jointly satisfiable.
-/
lemma gauss_lemma_divisibility_witness :
    ∃ m a b : ℤ, m ≠ 0 ∧ m ∣ a * b ∧ Int.gcd m a = 1 := by
  refine ⟨3, 2, 6, by norm_num, ⟨4, by norm_num⟩, ?_⟩
  decide

end Lemma1

section Lemma2

/--
Establishes the generalized Euclid's lemma: if a prime `p` divides the product
of a list of integers, then `p` divides at least one element of the list.
-/
theorem prime_dvd_list_prod
    (p : ℕ)
    (hp : Nat.Prime p)
    (l : List ℤ)
    (h_dvd : (p : ℤ) ∣ l.prod) :
    ∃ a ∈ l, (p : ℤ) ∣ a := by
  induction l with
  | nil =>
    -- Base impossible case: a prime cannot divide `1`.
    simp only [List.prod_nil] at h_dvd
    have h_p_dvd_one : p ∣ 1 := Int.ofNat_dvd.mp h_dvd
    exact False.elim (hp.not_dvd_one h_p_dvd_one)
  | cons a tl ih =>
    simp only [List.prod_cons] at h_dvd
    by_cases h_pa : (p : ℤ) ∣ a
    · exact ⟨a, List.mem_cons_self, h_pa⟩
    · -- Milestone 1: Since `p` is prime and `p ∤ a`, `Int.gcd p a = 1`.
      have h_coprime : Int.gcd (p : ℤ) a = 1 := by
        have h_dvd_p : Int.gcd (p : ℤ) a ∣ p := by
          have h1 : (Int.gcd (p : ℤ) a : ℤ) ∣ (p : ℤ) := Int.gcd_dvd_left (p : ℤ) a
          exact Int.ofNat_dvd.mp h1
        rcases hp.eq_one_or_self_of_dvd _ h_dvd_p with h1 | h_eq
        · exact h1
        · exfalso
          have h_dvd_a : (Int.gcd (p : ℤ) a : ℤ) ∣ a := Int.gcd_dvd_right (p : ℤ) a
          rw [h_eq] at h_dvd_a
          exact h_pa h_dvd_a
      -- Milestone 2: Apply Lemma 1 to obtain `p ∣ tl.prod`, then apply the inductive hypothesis.
      have h_p_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h_tl : (p : ℤ) ∣ tl.prod := gauss_lemma_divisibility (p : ℤ) a tl.prod h_p_ne h_dvd h_coprime
      rcases ih h_tl with ⟨x, hx_mem, hx_dvd⟩
      exact ⟨x, List.mem_cons_of_mem a hx_mem, hx_dvd⟩

/--
Certifies that the premises of `prime_dvd_list_prod` are jointly satisfiable
with a non-trivial list of factors.
-/
lemma prime_dvd_list_prod_witness :
    ∃ (p : ℕ) (l : List ℤ),
      Nat.Prime p ∧
      (p : ℤ) ∣ l.prod ∧
      2 ≤ l.length := by
  refine ⟨3, [2, 6], Nat.prime_three, ⟨4, by norm_num⟩, by norm_num⟩

end Lemma2

section Theorem1

/--
Helper establishing that if a prime `p` divides a product of natural numbers `l.prod`,
then `p` divides some factor in `l`.
-/
private lemma prime_dvd_nat_list_prod
    {p : ℕ}
    (hp : Nat.Prime p)
    {l : List ℕ}
    (h_dvd : p ∣ l.prod) :
    ∃ q ∈ l, p ∣ q := by
  have h_int : (p : ℤ) ∣ (l.map (Int.ofNat)).prod := by
    have h_map : ∀ m : List ℕ, (m.map Int.ofNat).prod = (m.prod : ℤ) := by
      intro m
      induction m with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        push_cast
        rfl
    rw [h_map l]
    exact Int.ofNat_dvd.mpr h_dvd
  rcases prime_dvd_list_prod p hp (l.map Int.ofNat) h_int with ⟨a, ha_mem, ha_dvd⟩
  rcases List.mem_map.mp ha_mem with ⟨q, hq_mem, rfl⟩
  exact ⟨q, hq_mem, Int.ofNat_dvd.mp ha_dvd⟩

/--
Establishes the existence half of the Fundamental Theorem of Arithmetic:
every natural number `n > 1` is equal to the product of a finite list of primes.
-/
theorem prime_factorization_exists
    (n : ℕ)
    (h_gt : 1 < n) :
    ∃ l : List ℕ, (∀ p ∈ l, Nat.Prime p) ∧ l.prod = n := by
  -- Strong induction on `n`.
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : Nat.Prime n
    · exact ⟨[n], by simp [hp], by simp⟩
    · -- Composite case: split `n = a * b` with `1 < a < n` and `1 < b < n`.
      have h_ne_one : n ≠ 1 := ne_of_gt h_gt
      have h_exists_dvd : ∃ a, a ∣ n ∧ 1 < a ∧ a < n := by
        have h_min_prime : Nat.Prime (Nat.minFac n) := Nat.minFac_prime h_ne_one
        have h_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
        have h_le : Nat.minFac n ≤ n := Nat.le_of_dvd (by omega) h_dvd
        have h_lt : Nat.minFac n < n := lt_of_le_of_ne h_le (fun h_eq => hp (h_eq ▸ h_min_prime))
        exact ⟨Nat.minFac n, h_dvd, h_min_prime.one_lt, h_lt⟩
      rcases h_exists_dvd with ⟨a, ⟨b, rfl⟩, ha_gt, ha_lt⟩
      have hb_gt : 1 < b := by
        by_contra h_le
        have hb_cases : b = 0 ∨ b = 1 := by omega
        rcases hb_cases with rfl | rfl
        · simp at h_gt
        · simp at ha_lt
      have hb_lt : b < a * b := by
        calc
          b = 1 * b := by ring
          _ < a * b := Nat.mul_lt_mul_of_pos_right ha_gt (by omega)
      rcases ih a ha_lt ha_gt with ⟨la, hla_prime, hla_prod⟩
      rcases ih b hb_lt hb_gt with ⟨lb, hlb_prime, hlb_prod⟩
      refine ⟨la ++ lb, ?_, ?_⟩
      · intro p hp_mem
        rcases List.mem_append.mp hp_mem with h_in_a | h_in_b
        · exact hla_prime p h_in_a
        · exact hlb_prime p h_in_b
      · rw [List.prod_append, hla_prod, hlb_prod]

/--
Establishes the uniqueness half of the Fundamental Theorem of Arithmetic:
two non-decreasing lists of primes with equal products are identical.
-/
theorem prime_factorization_unique
    (l₁ l₂ : List ℕ)
    (h₁ : ∀ p ∈ l₁, Nat.Prime p)
    (h₂ : ∀ q ∈ l₂, Nat.Prime q)
    (h_sorted₁ : l₁.Pairwise (· ≤ ·))
    (h_sorted₂ : l₂.Pairwise (· ≤ ·))
    (h_eq : l₁.prod = l₂.prod) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons q qs =>
      simp only [List.prod_nil, List.prod_cons] at h_eq
      have hq_prime : Nat.Prime q := h₂ q List.mem_cons_self
      have hq_dvd_one : q ∣ 1 := ⟨qs.prod, h_eq⟩
      exact False.elim (hq_prime.not_dvd_one hq_dvd_one)
  | cons p ps ih =>
    cases l₂ with
    | nil =>
      simp only [List.prod_cons, List.prod_nil] at h_eq
      have hp_prime : Nat.Prime p := h₁ p List.mem_cons_self
      have hp_dvd_one : p ∣ 1 := ⟨ps.prod, h_eq.symm⟩
      exact False.elim (hp_prime.not_dvd_one hp_dvd_one)
    | cons q qs =>
      have hp_prime : Nat.Prime p := h₁ p List.mem_cons_self
      have hq_prime : Nat.Prime q := h₂ q List.mem_cons_self
      -- Milestone 1: Show `p ≤ q` and `q ≤ p` via Lemma 2 and sortedness.
      have h_p_dvd_l₂ : p ∣ (q :: qs).prod := by
        rw [← h_eq, List.prod_cons]
        exact dvd_mul_right p ps.prod
      rcases prime_dvd_nat_list_prod hp_prime h_p_dvd_l₂ with ⟨r, hr_mem, hp_dvd_r⟩
      have hr_prime : Nat.Prime r := h₂ r hr_mem
      have hp_eq_r : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hp_dvd_r
      have hq_le_p : q ≤ p := by
        rw [hp_eq_r]
        rcases List.mem_cons.mp hr_mem with rfl | hr_qs
        · exact le_rfl
        · exact (List.pairwise_cons.mp h_sorted₂).1 r hr_qs
      have h_q_dvd_l₁ : q ∣ (p :: ps).prod := by
        rw [h_eq, List.prod_cons]
        exact dvd_mul_right q qs.prod
      rcases prime_dvd_nat_list_prod hq_prime h_q_dvd_l₁ with ⟨s, hs_mem, hq_dvd_s⟩
      have hs_prime : Nat.Prime s := h₁ s hs_mem
      have hq_eq_s : q = s := (Nat.prime_dvd_prime_iff_eq hq_prime hs_prime).mp hq_dvd_s
      have hp_le_q : p ≤ q := by
        rw [hq_eq_s]
        rcases List.mem_cons.mp hs_mem with rfl | hs_ps
        · exact le_rfl
        · exact (List.pairwise_cons.mp h_sorted₁).1 s hs_ps
      -- Milestone 2: Conclude `p = q`, cancel from the product, and apply the inductive hypothesis.
      have hpq : p = q := le_antisymm hp_le_q hq_le_p
      subst hpq
      simp only [List.prod_cons] at h_eq
      have h_tail_eq : ps.prod = qs.prod := Nat.eq_of_mul_eq_mul_left hp_prime.pos h_eq
      have h_tail : ps = qs := ih qs
        (fun x hx => h₁ x (List.mem_cons_of_mem p hx))
        (fun x hx => h₂ x (List.mem_cons_of_mem p hx))
        (List.pairwise_cons.mp h_sorted₁).2
        (List.pairwise_cons.mp h_sorted₂).2
        h_tail_eq
      rw [h_tail]

/--
Certifies that the premises of `prime_factorization_exists` and `prime_factorization_unique`
are jointly satisfiable by a composite integer with multiple distinct prime factors.
-/
lemma prime_factorization_witness :
    ∃ (n : ℕ) (l : List ℕ),
      1 < n ∧
      (∀ p ∈ l, Nat.Prime p) ∧
      l.Pairwise (· ≤ ·) ∧
      l.prod = n ∧
      2 ≤ l.length := by
  refine ⟨6, [2, 3], by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · simp

end Theorem1

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.gauss_lemma_divisibility' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauss_lemma_divisibility

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.gauss_lemma_divisibility_witness' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauss_lemma_divisibility_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.prime_dvd_list_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_dvd_list_prod

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.prime_dvd_list_prod_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_dvd_list_prod_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.prime_factorization_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_factorization_exists

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.prime_factorization_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_factorization_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.prime_factorization_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_factorization_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
