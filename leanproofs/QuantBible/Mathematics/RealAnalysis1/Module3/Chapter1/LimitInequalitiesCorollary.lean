-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.InequalitiesInvolvingLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Corollary: Limit Inequalities (Parts 1–4)
# Markdown Proof: [[Proof of the Corollary for Limit Inequalities]]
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

-- Zone 5: Primary Target Theorems

section LimitInequalitiesCorollary

/--
Corollary 2: If `x_n → A`, `y_n → B`, and there exists `N : ℕ` such that
`x_n ≥ y_n` for all `n > N`, then `A ≥ B`.
-/
theorem limit_inequalities_corollary_part2
    (x y : ℕ → ℝ)
    (A B : ℝ)
    (h_convX : ConvergesTo x A)
    (h_convY : ConvergesTo y B)
    (h_ge : ∃ N : ℕ, ∀ n : ℕ, N < n → x n ≥ y n) :
    A ≥ B := by
  by_contra h_not_ge
  have h_lt : A < B := lt_of_not_ge h_not_ge
  rcases h_ge with ⟨N, hN⟩
  rcases inequalities_involving_limits_part1 x y A B h_convX h_convY h_lt with ⟨N_star, hN_star⟩
  let M : ℕ := max N N_star + 1
  have hM_gt_N : N < M := Nat.lt_succ_of_le (le_max_left N N_star)
  have hM_gt_N_star : N_star < M := Nat.lt_succ_of_le (le_max_right N N_star)
  have h1 : x M ≥ y M := hN M hM_gt_N
  have h2 : x M < y M := hN_star M hM_gt_N_star
  linarith

/--
Corollary 1: If `x_n → A`, `y_n → B`, and there exists `N : ℕ` such that
`x_n > y_n` for all `n > N`, then `A ≥ B`.
-/
theorem limit_inequalities_corollary_part1
    (x y : ℕ → ℝ)
    (A B : ℝ)
    (h_convX : ConvergesTo x A)
    (h_convY : ConvergesTo y B)
    (h_gt : ∃ N : ℕ, ∀ n : ℕ, N < n → x n > y n) :
    A ≥ B := by
  rcases h_gt with ⟨N, hN⟩
  exact limit_inequalities_corollary_part2 x y A B h_convX h_convY
    ⟨N, fun n hn => le_of_lt (hN n hn)⟩

/--
Corollary 3: If `x_n → A`, `b : ℝ`, and there exists `N : ℕ` such that
`x_n > b` for all `n > N`, then `A ≥ b`.
-/
theorem limit_inequalities_corollary_part3
    (x : ℕ → ℝ)
    (A b : ℝ)
    (h_convX : ConvergesTo x A)
    (h_gt : ∃ N : ℕ, ∀ n : ℕ, N < n → x n > b) :
    A ≥ b := by
  let y : ℕ → ℝ := fun _ => b
  have h_convY : ConvergesTo y b := part1_ultimately_constant_converges y b 0 (fun _ _ => rfl)
  exact limit_inequalities_corollary_part1 x y A b h_convX h_convY h_gt

/--
Corollary 4: If `x_n → A`, `b : ℝ`, and there exists `N : ℕ` such that
`x_n ≥ b` for all `n > N`, then `A ≥ b`.
-/
theorem limit_inequalities_corollary_part4
    (x : ℕ → ℝ)
    (A b : ℝ)
    (h_convX : ConvergesTo x A)
    (h_ge : ∃ N : ℕ, ∀ n : ℕ, N < n → x n ≥ b) :
    A ≥ b := by
  let y : ℕ → ℝ := fun _ => b
  have h_convY : ConvergesTo y b := part1_ultimately_constant_converges y b 0 (fun _ _ => rfl)
  exact limit_inequalities_corollary_part2 x y A b h_convX h_convY h_ge

end LimitInequalitiesCorollary

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of all four parts of `limit_inequalities_corollary`
are jointly satisfiable by concrete sequences.
-/
lemma limit_inequalities_corollary_witness :
    (∃ (x y : ℕ → ℝ) (A B : ℝ),
      ConvergesTo x A ∧ ConvergesTo y B ∧ (∃ N : ℕ, ∀ n : ℕ, N < n → x n > y n) ∧ A ≥ B) ∧
    (∃ (x y : ℕ → ℝ) (A B : ℝ),
      ConvergesTo x A ∧ ConvergesTo y B ∧ (∃ N : ℕ, ∀ n : ℕ, N < n → x n ≥ y n) ∧ A ≥ B) ∧
    (∃ (x : ℕ → ℝ) (A b : ℝ),
      ConvergesTo x A ∧ (∃ N : ℕ, ∀ n : ℕ, N < n → x n > b) ∧ A ≥ b) ∧
    (∃ (x : ℕ → ℝ) (A b : ℝ),
      ConvergesTo x A ∧ (∃ N : ℕ, ∀ n : ℕ, N < n → x n ≥ b) ∧ A ≥ b) := by
  let x : ℕ → ℝ := fun _ => 1
  let y : ℕ → ℝ := fun _ => 0
  have hx : ConvergesTo x 1 := part1_ultimately_constant_converges x 1 0 (fun _ _ => rfl)
  have hy : ConvergesTo y 0 := part1_ultimately_constant_converges y 0 0 (fun _ _ => rfl)
  have h_gt_xy : ∃ N : ℕ, ∀ n : ℕ, N < n → x n > y n := ⟨0, fun _ _ => by dsimp [x, y]; norm_num⟩
  have h_ge_xy : ∃ N : ℕ, ∀ n : ℕ, N < n → x n ≥ y n := ⟨0, fun _ _ => by dsimp [x, y]; norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨x, y, 1, 0, hx, hy, h_gt_xy, limit_inequalities_corollary_part1 x y 1 0 hx hy h_gt_xy⟩
  · exact ⟨x, y, 1, 0, hx, hy, h_ge_xy, limit_inequalities_corollary_part2 x y 1 0 hx hy h_ge_xy⟩
  · exact ⟨x, 1, 0, hx, h_gt_xy, limit_inequalities_corollary_part3 x 1 0 hx h_gt_xy⟩
  · exact ⟨x, 1, 0, hx, h_ge_xy, limit_inequalities_corollary_part4 x 1 0 hx h_ge_xy⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.limit_inequalities_corollary_part1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_inequalities_corollary_part1

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.limit_inequalities_corollary_part2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_inequalities_corollary_part2

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.limit_inequalities_corollary_part3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_inequalities_corollary_part3

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.limit_inequalities_corollary_part4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_inequalities_corollary_part4

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.limit_inequalities_corollary_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_inequalities_corollary_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
