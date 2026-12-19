-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BasicPropertiesOfLimits

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem: Arithmetic Properties of Limits (Parts 1–5)
# Markdown Proof: [[Proof of Arithmetic Operations Involving Limits]]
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

section Part1

/--
Part 1 (Theorem 1): If `x_n → A` and `y_n → B`, then `x_n + y_n → A + B`.
-/
theorem part1_sum_converges
    (x y : ℕ → ℝ)
    (A B : ℝ)
    (hx : ConvergesTo x A)
    (hy : ConvergesTo y B) :
    ConvergesTo (fun n => x n + y n) (A + B) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  rcases hx (ε / 2) hε2 with ⟨N₁, hN₁⟩
  rcases hy (ε / 2) hε2 with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ < n := lt_of_le_of_lt (le_max_left N₁ N₂) hn
  have hn₂ : N₂ < n := lt_of_le_of_lt (le_max_right N₁ N₂) hn
  have h1 : |x n - A| < ε / 2 := hN₁ n hn₁
  have h2 : |y n - B| < ε / 2 := hN₂ n hn₂
  calc
    |x n + y n - (A + B)| = |(x n - A) + (y n - B)| := by ring_nf
    _ ≤ |x n - A| + |y n - B| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

end Part1

section Part2

/--
Part 2 (Theorem 2): If `x_n → A` and `y_n → B`, then `x_n * y_n → A * B`.
-/
theorem part2_product_converges
    (x y : ℕ → ℝ)
    (A B : ℝ)
    (hx : ConvergesTo x A)
    (hy : ConvergesTo y B) :
    ConvergesTo (fun n => x n * y n) (A * B) := by
  rcases part4_convergent_bounded x A hx with ⟨M, hM_pos, hM⟩
  intro ε hε
  have hεM : 0 < ε / (2 * M) := div_pos hε (by linarith)
  have hB1_pos : 0 < |B| + 1 := by linarith [abs_nonneg B]
  have hεB : 0 < ε / (2 * (|B| + 1)) := div_pos hε (by linarith)
  rcases hy (ε / (2 * M)) hεM with ⟨N₁, hN₁⟩
  rcases hx (ε / (2 * (|B| + 1))) hεB with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ < n := lt_of_le_of_lt (le_max_left N₁ N₂) hn
  have hn₂ : N₂ < n := lt_of_le_of_lt (le_max_right N₁ N₂) hn
  have hxn : |x n| ≤ M := le_of_lt (hM n)
  have h1 : |y n - B| < ε / (2 * M) := hN₁ n hn₁
  have h2 : |x n - A| < ε / (2 * (|B| + 1)) := hN₂ n hn₂
  have hterm1 : M * |y n - B| < ε / 2 := by
    have := mul_lt_mul_of_pos_left h1 hM_pos
    have hcalc : M * (ε / (2 * M)) = ε / 2 := by field_simp
    linarith
  have hterm2 : |B| * |x n - A| < ε / 2 := by
    have h_le : |B| * |x n - A| ≤ (|B| + 1) * |x n - A| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h_lt : (|B| + 1) * |x n - A| < (|B| + 1) * (ε / (2 * (|B| + 1))) :=
      mul_lt_mul_of_pos_left h2 hB1_pos
    have hcalc : (|B| + 1) * (ε / (2 * (|B| + 1))) = ε / 2 := by field_simp
    linarith
  calc
    |x n * y n - A * B| = |x n * (y n - B) + B * (x n - A)| := by ring_nf
    _ ≤ |x n * (y n - B)| + |B * (x n - A)| := abs_add_le _ _
    _ = |x n| * |y n - B| + |B| * |x n - A| := by rw [abs_mul, abs_mul]
    _ ≤ M * |y n - B| + |B| * |x n - A| := by
        have := mul_le_mul_of_nonneg_right hxn (abs_nonneg (y n - B))
        linarith
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := by ring

end Part2

section Part3

/--
Helper for Part 3: If `y_n → B`, `B ≠ 0`, and `y_n ≠ 0` eventually, then `1 / y_n → 1 / B`.
-/
theorem part3_inv_converges
    (y : ℕ → ℝ)
    (B : ℝ)
    (hy : ConvergesTo y B)
    (hB : B ≠ 0)
    (h_tail_ne : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → y n ≠ 0) :
    ConvergesTo (fun n => (y n)⁻¹) B⁻¹ := by
  rcases h_tail_ne with ⟨N₀, hN₀⟩
  have hB_pos : 0 < |B| := abs_pos.mpr hB
  rcases hy (|B| / 2) (by linarith) with ⟨N₁, hN₁⟩
  intro ε hε
  have hδ : 0 < ε * |B| ^ 2 / 2 := by positivity
  rcases hy (ε * |B| ^ 2 / 2) hδ with ⟨N₂, hN₂⟩
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro n hn
  have hn₀ : N₀ < n := lt_of_le_of_lt (le_max_left N₀ (max N₁ N₂)) hn
  have hn₁₂ : max N₁ N₂ < n := lt_of_le_of_lt (le_max_right N₀ (max N₁ N₂)) hn
  have hn₁ : N₁ < n := lt_of_le_of_lt (le_max_left N₁ N₂) hn₁₂
  have hn₂ : N₂ < n := lt_of_le_of_lt (le_max_right N₁ N₂) hn₁₂
  have hyn_ne : y n ≠ 0 := hN₀ n hn₀
  have hyn_pos : 0 < |y n| := abs_pos.mpr hyn_ne
  have h1 : |y n - B| < |B| / 2 := hN₁ n hn₁
  have h_rev : |B| - |y n| ≤ |B - y n| := abs_sub_abs_le_abs_sub B (y n)
  have h_abs_comm : |B - y n| = |y n - B| := abs_sub_comm B (y n)
  have h_lower : |B| / 2 < |y n| := by linarith
  have h2 : |y n - B| < ε * |B| ^ 2 / 2 := hN₂ n hn₂
  have h_denom_pos : 0 < |y n| * |B| := mul_pos hyn_pos hB_pos
  have h_inv_eq : |(y n)⁻¹ - B⁻¹| = |y n - B| / (|y n| * |B|) := by
    have : (y n)⁻¹ - B⁻¹ = (B - y n) / (y n * B) := by field_simp
    rw [this, abs_div, abs_mul, abs_sub_comm]
  rw [h_inv_eq]
  rw [div_lt_iff₀ h_denom_pos]
  have h_mul : ε * (|B| ^ 2 / 2) < ε * (|y n| * |B|) := by
    have : |B| ^ 2 / 2 < |y n| * |B| := by nlinarith
    exact mul_lt_mul_of_pos_left this hε
  linarith

/--
Part 3 (Theorem 3): If `x_n → A`, `y_n → B`, `B ≠ 0`, and `y_n ≠ 0` eventually,
then `x_n / y_n → A / B`.
-/
theorem part3_quotient_converges
    (x y : ℕ → ℝ)
    (A B : ℝ)
    (hx : ConvergesTo x A)
    (hy : ConvergesTo y B)
    (hB : B ≠ 0)
    (h_tail_ne : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → y n ≠ 0) :
    ConvergesTo (fun n => x n / y n) (A / B) := by
  have h_inv : ConvergesTo (fun n => (y n)⁻¹) B⁻¹ :=
    part3_inv_converges y B hy hB h_tail_ne
  have h_prod := part2_product_converges x (fun n => (y n)⁻¹) A B⁻¹ hx h_inv
  simpa [div_eq_mul_inv] using h_prod

end Part3

section Part4

/--
Part 4 (Theorem 4): If `x_n → A` and `c ∈ ℝ`, then `c * x_n → c * A`.
-/
theorem part4_scalar_mul_converges
    (x : ℕ → ℝ)
    (A c : ℝ)
    (hx : ConvergesTo x A) :
    ConvergesTo (fun n => c * x n) (c * A) := by
  by_cases hc : c = 0
  · subst hc
    intro ε hε
    refine ⟨0, ?_⟩
    intro n _
    simpa using hε
  · intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    rcases hx (ε / |c|) (div_pos hε hc_pos) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    have h1 : |x n - A| < ε / |c| := hN n hn
    calc
      |c * x n - c * A| = |c * (x n - A)| := by ring_nf
      _ = |c| * |x n - A| := abs_mul c (x n - A)
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h1 hc_pos
      _ = ε := by field_simp

end Part4

section Part5

/--
Part 5a (Theorem 5, natural exponent): If `x_n → A` and `p ∈ ℕ`, then `x_n ^ p → A ^ p`.
-/
theorem part5_nat_pow_converges
    (x : ℕ → ℝ)
    (A : ℝ)
    (hx : ConvergesTo x A)
    (p : ℕ) :
    ConvergesTo (fun n => (x n) ^ p) (A ^ p) := by
  induction p with
  | zero =>
    intro ε hε
    refine ⟨0, ?_⟩
    intro n _
    simpa using hε
  | succ k ih =>
    have h_prod := part2_product_converges (fun n => (x n) ^ k) x (A ^ k) A ih hx
    simpa [pow_succ] using h_prod

/--
Part 5b (Theorem 5, real exponent): If `x_n → A` with `A > 0` and `x_n > 0` for all `n`,
then for any `p ∈ ℝ`, `x_n ^ p → A ^ p`.
-/
theorem part5_rpow_converges
    (x : ℕ → ℝ)
    (A p : ℝ)
    (hx : ConvergesTo x A)
    (hA : 0 < A)
    (hx_pos : ∀ n : ℕ, 0 < x n) :
    ConvergesTo (fun n => (x n) ^ p) (A ^ p) := by
  by_cases hp : p = 0
  · subst hp
    intro ε hε
    refine ⟨0, ?_⟩
    intro n _
    simpa using hε
  · have h_cont : ContinuousAt (fun t : ℝ => t ^ p) A :=
      Real.continuousAt_rpow_const A p (Or.inl hA.ne')
    intro ε hε
    rw [Metric.continuousAt_iff] at h_cont
    rcases h_cont ε hε with ⟨δ, hδ_pos, hδ⟩
    rcases hx δ hδ_pos with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    have h_dist : dist (x n) A < δ := by
      simpa [Real.dist_eq] using hN n hn
    have h_res : dist ((x n) ^ p) (A ^ p) < ε := hδ h_dist
    have _ := hx_pos n
    simpa [Real.dist_eq] using h_res

end Part5

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of Parts 1–5 are jointly satisfiable by concrete positive
convergent sequences (`x_n = 2`, `y_n = 3`).
-/
lemma arithmetic_properties_of_limits_witness :
    ∃ (x y : ℕ → ℝ) (A B : ℝ),
      ConvergesTo x A ∧ ConvergesTo y B ∧
      0 < A ∧ B ≠ 0 ∧
      (∀ n : ℕ, 0 < x n) ∧
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → y n ≠ 0) ∧
      ConvergesTo (fun n => x n + y n) (A + B) ∧
      ConvergesTo (fun n => x n * y n) (A * B) ∧
      ConvergesTo (fun n => x n / y n) (A / B) ∧
      ConvergesTo (fun n => (2 : ℝ) * x n) ((2 : ℝ) * A) ∧
      ConvergesTo (fun n => (x n) ^ (1 / 2 : ℝ)) (A ^ (1 / 2 : ℝ)) := by
  let x : ℕ → ℝ := fun _ => 2
  let y : ℕ → ℝ := fun _ => 3
  have hx : ConvergesTo x 2 := part1_ultimately_constant_converges x 2 0 (fun _ _ => rfl)
  have hy : ConvergesTo y 3 := part1_ultimately_constant_converges y 3 0 (fun _ _ => rfl)
  have h_pos : ∀ n : ℕ, 0 < x n := fun _ => by norm_num [x]
  have h_ne : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → y n ≠ 0 := ⟨0, fun _ _ => by norm_num [y]⟩
  refine ⟨x, y, 2, 3, hx, hy, by norm_num, by norm_num, h_pos, h_ne, ?_, ?_, ?_, ?_, ?_⟩
  · exact part1_sum_converges x y 2 3 hx hy
  · exact part2_product_converges x y 2 3 hx hy
  · exact part3_quotient_converges x y 2 3 hx hy (by norm_num) h_ne
  · exact part4_scalar_mul_converges x 2 2 hx
  · exact part5_rpow_converges x 2 (1 / 2 : ℝ) hx (by norm_num) h_pos

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part1_sum_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part1_sum_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part2_product_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part2_product_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part3_quotient_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part3_quotient_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part4_scalar_mul_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part4_scalar_mul_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part5_nat_pow_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part5_nat_pow_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.part5_rpow_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms part5_rpow_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.arithmetic_properties_of_limits_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms arithmetic_properties_of_limits_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
