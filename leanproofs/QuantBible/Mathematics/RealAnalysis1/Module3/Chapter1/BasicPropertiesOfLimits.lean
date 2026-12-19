-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem: Basic Properties of Limits (Parts 1–4)
# Markdown Proof: [[Proof of the Basic Properties of Limits]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Local Definitions

/-- Definition of sequence convergence in `ℝ`: `x_n → A` as `n → ∞`. -/
def ConvergesTo (x : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n → |x n - A| < ε

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Part1

/--
Part 1 (Theorem 1): Every ultimately constant sequence converges to its eventual constant value.
-/
theorem part1_ultimately_constant_converges
    (x : ℕ → ℝ)
    (A : ℝ)
    (N : ℕ)
    (h_const : ∀ n : ℕ, N < n → x n = A) :
    ConvergesTo x A := by
  intro ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have h_eq : x n = A := h_const n hn
  calc
    |x n - A| = |A - A| := by rw [h_eq]
    _ = 0 := by norm_num
    _ < ε := hε

end Part1

section Part2

/--
Part 2 (Theorem 2): If `x_n → A`, then every neighborhood `V` of `A`
(containing an open `ε`-ball `(A - ε, A + ε)`) contains all but finitely many terms of `x`.
-/
theorem part2_neighborhood_contains_tail
    (x : ℕ → ℝ)
    (A : ℝ)
    (V : Set ℝ)
    (h_conv : ConvergesTo x A)
    (h_nbhd : ∃ ε : ℝ, 0 < ε ∧ Set.Ioo (A - ε) (A + ε) ⊆ V) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → x n ∈ V := by
  rcases h_nbhd with ⟨ε, hε, h_sub⟩
  rcases h_conv ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have h_abs : |x n - A| < ε := hN n hn
  have h_bounds : A - ε < x n ∧ x n < A + ε := by
    have h_pair := abs_lt.mp h_abs
    constructor <;> linarith
  have h_in_ball : x n ∈ Set.Ioo (A - ε) (A + ε) := h_bounds
  exact h_sub h_in_ball

end Part2

section Part3

/--
Part 3 (Theorem 3): Uniqueness of limits. If a sequence converges to both `A` and `B`,
then `A = B`.
-/
theorem part3_limit_unique
    (x : ℕ → ℝ)
    (A B : ℝ)
    (h_convA : ConvergesTo x A)
    (h_convB : ConvergesTo x B) :
    A = B := by
  by_contra h_ne
  have h_pos : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr h_ne)
  let ε : ℝ := |A - B| / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  rcases h_convA ε hε with ⟨N₁, hN₁⟩
  rcases h_convB ε hε with ⟨N₂, hN₂⟩
  let N : ℕ := max N₁ N₂
  let n : ℕ := N + 1
  have hn₁ : N₁ < n := by
    dsimp [n, N]
    omega
  have hn₂ : N₂ < n := by
    dsimp [n, N]
    omega
  have hA : |x n - A| < ε := hN₁ n hn₁
  have hB : |x n - B| < ε := hN₂ n hn₂
  have h_tri : |A - B| ≤ |x n - A| + |x n - B| := by
    calc
      |A - B| = |(A - x n) + (x n - B)| := by
        congr 1
        linarith
      _ ≤ |A - x n| + |x n - B| := abs_add_le _ _
      _ = |x n - A| + |x n - B| := by rw [abs_sub_comm]
  have h_lt : |A - B| < 2 * ε := by
    linarith
  have h_two_eps : 2 * ε = |A - B| := by
    dsimp [ε]
    linarith
  linarith

end Part3

section Part4

/--
Part 4 (Theorem 4): Every convergent sequence in `ℝ` is bounded.
-/
theorem part4_convergent_bounded
    (x : ℕ → ℝ)
    (A : ℝ)
    (h_conv : ConvergesTo x A) :
    ∃ M' : ℝ, 0 < M' ∧ ∀ n : ℕ, |x n| < M' := by
  rcases h_conv 1 (by norm_num) with ⟨N, hN⟩
  have h_tail : ∀ n : ℕ, N < n → |x n| < |A| + 1 := by
    intro n hn
    have h_abs : |x n - A| < 1 := hN n hn
    have h_rev : |x n| - |A| ≤ |x n - A| := abs_sub_abs_le_abs_sub (x n) A
    linarith
  let s : Finset ℕ := Finset.range (N + 1)
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let M_init : ℝ := s.sup' hs_ne (fun k => |x k|)
  let M : ℝ := max M_init (|A| + 1)
  have hM_pos : 0 < M := by
    have h_abs_nonneg : 0 ≤ |A| := abs_nonneg A
    have h_le : |A| + 1 ≤ M := le_max_right _ _
    linarith
  let M' : ℝ := M + 1
  refine ⟨M', by linarith, ?_⟩
  intro n
  by_cases hn : n ≤ N
  · have h_mem : n ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have h_le_init : |x n| ≤ M_init := Finset.le_sup' (fun k => |x k|) h_mem
    have h_le_M : M_init ≤ M := le_max_left _ _
    linarith
  · have h_gt : N < n := Nat.lt_of_not_ge hn
    have h_lt : |x n| < |A| + 1 := h_tail n h_gt
    have h_le_M : |A| + 1 ≤ M := le_max_right _ _
    linarith

end Part4

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `part1_ultimately_constant_converges`..`part4_convergent_bounded`
are jointly satisfiable by a concrete convergent sequence (`x_n = 1` for `n > 0`, `x_0 = 0`).
-/
lemma basic_properties_of_limits_witness :
    ∃ (x : ℕ → ℝ) (A : ℝ) (N : ℕ),
      (∀ n : ℕ, N < n → x n = A) ∧
      ConvergesTo x A := by
  let x : ℕ → ℝ := fun n => if n = 0 then 0 else 1
  have h_const : ∀ n : ℕ, 0 < n → x n = 1 := by
    intro n hn
    dsimp [x]
    simp [Nat.ne_of_gt hn]
  refine ⟨x, 1, 0, h_const, ?_⟩
  exact part1_ultimately_constant_converges x 1 0 h_const

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part1_ultimately_constant_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part1_ultimately_constant_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part2_neighborhood_contains_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part2_neighborhood_contains_tail

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part3_limit_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part3_limit_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part4_convergent_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part4_convergent_bounded

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.basic_properties_of_limits_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms basic_properties_of_limits_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
