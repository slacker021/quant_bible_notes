-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BasicPropertiesOfLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem: Inequalities Involving Limits (Parts 1–2)
# Markdown Proof: [[Proof of Inequalities Involving Limits]]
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

section InequalitiesInvolvingLimits

/--
Theorem 1: If `x_n → A`, `y_n → B`, and `A < B`, then there exists `N : ℕ`
such that `x_n < y_n` for all `n > N`.
-/
theorem inequalities_involving_limits_part1
    (x y : ℕ → ℝ)
    (A B : ℝ)
    (h_convX : ConvergesTo x A)
    (h_convY : ConvergesTo y B)
    (h_lt : A < B) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → x n < y n := by
  let ε : ℝ := (B - A) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  rcases h_convX ε hε with ⟨N₁, hN₁⟩
  rcases h_convY ε hε with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ < n := lt_of_le_of_lt (le_max_left N₁ N₂) hn
  have hn₂ : N₂ < n := lt_of_le_of_lt (le_max_right N₁ N₂) hn
  have hX : |x n - A| < ε := hN₁ n hn₁
  have hY : |y n - B| < ε := hN₂ n hn₂
  have hX_upper : x n < (A + B) / 2 := by
    have h_pair := abs_lt.mp hX
    dsimp [ε] at h_pair
    linarith
  have hY_lower : (A + B) / 2 < y n := by
    have h_pair := abs_lt.mp hY
    dsimp [ε] at h_pair
    linarith
  linarith

/--
Theorem 2 (Squeeze Theorem): If `x_n ≤ y_n ≤ z_n` for all `n > N₀` and
`x_n → A`, `z_n → A`, then `y_n → A`.
-/
theorem squeeze_theorem
    (x y z : ℕ → ℝ)
    (A : ℝ)
    (N₀ : ℕ)
    (h_bound : ∀ n : ℕ, N₀ < n → x n ≤ y n ∧ y n ≤ z n)
    (h_convX : ConvergesTo x A)
    (h_convZ : ConvergesTo z A) :
    ConvergesTo y A := by
  intro ε hε
  rcases h_convX ε hε with ⟨N₁, hN₁⟩
  rcases h_convZ ε hε with ⟨N₂, hN₂⟩
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro n hn
  have hn₀ : N₀ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn₁₂ : max N₁ N₂ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn₁ : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn₁₂
  have hn₂ : N₂ < n := lt_of_le_of_lt (le_max_right _ _) hn₁₂
  have h_le := h_bound n hn₀
  have hX : |x n - A| < ε := hN₁ n hn₁
  have hZ : |z n - A| < ε := hN₂ n hn₂
  have hX_bounds := abs_lt.mp hX
  have hZ_bounds := abs_lt.mp hZ
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end InequalitiesInvolvingLimits

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `inequalities_involving_limits_part1` and
`squeeze_theorem` are jointly satisfiable by concrete sequences.
-/
lemma inequalities_involving_limits_witness :
    (∃ (x y : ℕ → ℝ) (A B : ℝ),
      ConvergesTo x A ∧ ConvergesTo y B ∧ A < B ∧
      ∃ N : ℕ, ∀ n : ℕ, N < n → x n < y n) ∧
    (∃ (x y z : ℕ → ℝ) (A : ℝ) (N₀ : ℕ),
      (∀ n : ℕ, N₀ < n → x n ≤ y n ∧ y n ≤ z n) ∧
      ConvergesTo x A ∧ ConvergesTo z A ∧ ConvergesTo y A) := by
  constructor
  · let x : ℕ → ℝ := fun _ => 0
    let y : ℕ → ℝ := fun _ => 1
    have hx : ConvergesTo x 0 := part1_ultimately_constant_converges x 0 0 (fun _ _ => rfl)
    have hy : ConvergesTo y 1 := part1_ultimately_constant_converges y 1 0 (fun _ _ => rfl)
    refine ⟨x, y, 0, 1, hx, hy, by norm_num, ?_⟩
    exact inequalities_involving_limits_part1 x y 0 1 hx hy (by norm_num)
  · let x : ℕ → ℝ := fun _ => 0
    let y : ℕ → ℝ := fun _ => 0
    let z : ℕ → ℝ := fun _ => 0
    have h_bound : ∀ n : ℕ, 0 < n → x n ≤ y n ∧ y n ≤ z n := fun _ _ => ⟨le_rfl, le_rfl⟩
    have hx : ConvergesTo x 0 := part1_ultimately_constant_converges x 0 0 (fun _ _ => rfl)
    have hz : ConvergesTo z 0 := part1_ultimately_constant_converges z 0 0 (fun _ _ => rfl)
    refine ⟨x, y, z, 0, 0, h_bound, hx, hz, ?_⟩
    exact squeeze_theorem x y z 0 0 h_bound hx hz

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.inequalities_involving_limits_part1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inequalities_involving_limits_part1

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.squeeze_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squeeze_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.inequalities_involving_limits_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inequalities_involving_limits_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
