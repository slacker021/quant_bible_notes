-- Zone 1: Targeted Imports
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Basic

/-!
# Volume: Linear Analysis 1 (Module 1 - Formal Vector Spaces)
# Chapter: Chapter 1
# Target: Proposition 1 & Proposition 2: Positive Integer Exponent Laws in F
# Markdown Proof: [[Proof of Positive Integer Exponent Laws in F]]
# Primary Source: Standard field algebra (Axler, *Linear Algebra Done Right*, 4th ed., 2024;
  Field axioms for ℝ and ℂ, ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Positive integers are represented by `ℕ` with explicit positivity guards (`1 ≤ m`, `1 ≤ n`).
  Additional Lean-only technical typeclasses: `[Field F]` (modeling `F ∈ {ℝ, ℂ}`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1

variable {F : Type*} [Field F]

section Proposition1

/--
Auxiliary additive exponent law in a field `F`: for every `α : F` and positive integers
`m, k : ℕ` (`1 ≤ m`, `1 ≤ k`), `α ^ m * α ^ k = α ^ (m + k)`.
Proven by induction on `k` starting from `k = 1`.
-/
theorem positive_exponent_add
    (α : F)
    (m k : ℕ)
    (h_m : 1 ≤ m)
    (h_k : 1 ≤ k) :
    α ^ m * α ^ k = α ^ (m + k) := by
  have _ : 0 < m := h_m
  induction k, h_k using Nat.le_induction with
  | base =>
    -- Boundary case k = 1: α ^ m * α ^ 1 = α ^ m * α = α ^ (m + 1).
    calc
      α ^ m * α ^ 1 = α ^ m * α := by rw [pow_one]
      _ = α ^ (m + 1) := by rw [← pow_succ]
  | succ k _ ih =>
    -- Inductive step: k → k + 1 using associativity of multiplication in F.
    calc
      α ^ m * α ^ (k + 1) = α ^ m * (α ^ k * α) := by rw [pow_succ]
      _ = (α ^ m * α ^ k) * α := by rw [← mul_assoc]
      _ = α ^ (m + k) * α := by rw [ih]
      _ = α ^ ((m + k) + 1) := by rw [← pow_succ]
      _ = α ^ (m + (k + 1)) := by rw [Nat.add_assoc]

/--
Proposition 1 (Multiplicative Exponent Law): for every `α : F` and positive integers
`m, n : ℕ` (`1 ≤ m`, `1 ≤ n`), `(α ^ m) ^ n = α ^ (m * n)`.
Proven by induction on `n` starting from `n = 1`.
-/
theorem positive_exponent_mul
    (α : F)
    (m n : ℕ)
    (h_m : 1 ≤ m)
    (h_n : 1 ≤ n) :
    (α ^ m) ^ n = α ^ (m * n) := by
  induction n, h_n using Nat.le_induction with
  | base =>
    -- Boundary case n = 1: (α ^ m) ^ 1 = α ^ m = α ^ (m * 1).
    calc
      (α ^ m) ^ 1 = α ^ m := by rw [pow_one]
      _ = α ^ (m * 1) := by rw [Nat.mul_one]
  | succ n h_n_pos ih =>
    -- Inductive step: n → n + 1 invoking `positive_exponent_add`.
    have h_mn_pos : 1 ≤ m * n := Nat.mul_le_mul h_m h_n_pos
    calc
      (α ^ m) ^ (n + 1) = (α ^ m) ^ n * α ^ m := by rw [pow_succ]
      _ = α ^ (m * n) * α ^ m := by rw [ih]
      _ = α ^ (m * n + m) := by rw [positive_exponent_add α (m * n) m h_mn_pos h_m]
      _ = α ^ (m * (n + 1)) := by rw [Nat.mul_succ]

/--
Certifies that the hypotheses of `positive_exponent_add` and `positive_exponent_mul`
are jointly satisfiable by the explicit witness `α = 1 : F` and `m = n = 1`.
-/
lemma proposition_1_witness :
    ∃ (α : F) (m n : ℕ),
      α = 1 ∧ α ≠ 0 ∧ 1 ≤ m ∧ 1 ≤ n ∧
      α ^ m * α ^ n = α ^ (m + n) ∧
      (α ^ m) ^ n = α ^ (m * n) := by
  refine ⟨1, 1, 1, rfl, one_ne_zero, le_rfl, le_rfl, ?_, ?_⟩
  · exact positive_exponent_add (1 : F) 1 1 le_rfl le_rfl
  · exact positive_exponent_mul (1 : F) 1 1 le_rfl le_rfl

end Proposition1

section Proposition2

/--
Proposition 2 (Power of a Product Law): for every `α, β : F` and positive integer
`m : ℕ` (`1 ≤ m`), `(α * β) ^ m = α ^ m * β ^ m`.
Proven by induction on `m` starting from `m = 1`.
-/
theorem positive_exponent_distrib
    (α β : F)
    (m : ℕ)
    (h_m : 1 ≤ m) :
    (α * β) ^ m = α ^ m * β ^ m := by
  induction m, h_m using Nat.le_induction with
  | base =>
    -- Boundary case m = 1: (α * β) ^ 1 = α * β = α ^ 1 * β ^ 1.
    calc
      (α * β) ^ 1 = α * β := by rw [pow_one]
      _ = α ^ 1 * β ^ 1 := by rw [pow_one, pow_one]
  | succ m _ ih =>
    -- Inductive step: m → m + 1 using associativity and commutativity of multiplication.
    calc
      (α * β) ^ (m + 1) = (α * β) ^ m * (α * β) := by rw [pow_succ]
      _ = (α ^ m * β ^ m) * (α * β) := by rw [ih]
      _ = α ^ m * ((β ^ m * α) * β) := by rw [mul_assoc, ← mul_assoc (β ^ m) α β]
      _ = α ^ m * ((α * β ^ m) * β) := by rw [mul_comm (β ^ m) α]
      _ = (α ^ m * α) * (β ^ m * β) := by rw [mul_assoc α (β ^ m) β, ← mul_assoc]
      _ = α ^ (m + 1) * β ^ (m + 1) := by rw [← pow_succ, ← pow_succ]

/--
Certifies that the hypotheses of `positive_exponent_distrib` are jointly satisfiable
by the explicit witness `α = β = 1 : F` and `m = 1`.
-/
lemma proposition_2_witness :
    ∃ (α β : F) (m : ℕ),
      α = 1 ∧ β = 1 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 1 ≤ m ∧
      (α * β) ^ m = α ^ m * β ^ m := by
  refine ⟨1, 1, 1, rfl, rfl, one_ne_zero, one_ne_zero, le_rfl, ?_⟩
  exact positive_exponent_distrib (1 : F) (1 : F) 1 le_rfl

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.positive_exponent_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_exponent_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.positive_exponent_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_exponent_mul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.proposition_1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.positive_exponent_distrib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_exponent_distrib

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.proposition_2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1
