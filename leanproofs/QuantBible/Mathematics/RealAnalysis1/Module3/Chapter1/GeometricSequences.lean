-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Limits
# Target: Theorem: Convergence of Geometric Sequences
# Markdown Proof: [[Proof of Theorem About r and n]]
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

-- Zone 3: Case Lemmas Mirroring the Markdown Proof

/--
Cases 1–3: For `|r| < 1`, the geometric sequence `r ^ n` converges to `0`.
-/
theorem geometric_sequence_tendsto_zero_of_abs_lt_one {r : ℝ} (h : |r| < 1) :
    Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds 0) := by
  have h_abs : Filter.Tendsto (fun n : ℕ => |r| ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) h
  rw [Metric.tendsto_atTop] at h_abs ⊢
  intro ε hε
  rcases h_abs ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  simpa [Real.dist_eq, abs_pow, abs_of_nonneg (pow_nonneg (abs_nonneg r) n)] using hN n hn

/--
Case 4: For `r = 1`, the constant geometric sequence `1 ^ n` converges to `1`.
-/
theorem geometric_sequence_tendsto_one :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) ^ n) Filter.atTop (nhds 1) := by
  simp

/--
Case 5: For `r > 1`, the geometric sequence `r ^ n` diverges to `+∞` and hence
does not converge to any finite real limit.
-/
theorem geometric_sequence_not_convergent_of_one_lt {r : ℝ} (h : 1 < r) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have h_top : Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h
  have h_ev1 : ∀ᶠ n in Filter.atTop, r ^ n < L + 1 :=
    hL.eventually (gt_mem_nhds (by linarith))
  have h_ev2 : ∀ᶠ n in Filter.atTop, L + 1 ≤ r ^ n :=
    h_top.eventually_ge_atTop (L + 1)
  rcases (h_ev1.and h_ev2).exists with ⟨n, hn1, hn2⟩
  linarith

/--
Case 6a: For `r = -1`, the alternating sequence `(-1) ^ n` does not converge.
-/
theorem geometric_sequence_not_convergent_of_neg_one :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  rw [Metric.tendsto_atTop] at hL
  rcases hL (1 / 2) (by norm_num) with ⟨N, hN⟩
  have h1 : |(-1 : ℝ) ^ N - L| < 1 / 2 := by
    simpa [Real.dist_eq] using hN N le_rfl
  have h2 : |(-1 : ℝ) ^ (N + 1) - L| < 1 / 2 := by
    simpa [Real.dist_eq] using hN (N + 1) (Nat.le_succ N)
  have h_diff : |(-1 : ℝ) ^ (N + 1) - (-1 : ℝ) ^ N| = 2 := by
    rw [pow_succ, show (-1 : ℝ) ^ N * (-1) - (-1 : ℝ) ^ N = -2 * (-1 : ℝ) ^ N by ring]
    simp [abs_mul, abs_pow]
  have h_tri : |(-1 : ℝ) ^ (N + 1) - (-1 : ℝ) ^ N| ≤
      |(-1 : ℝ) ^ (N + 1) - L| + |(-1 : ℝ) ^ N - L| := by
    calc |(-1 : ℝ) ^ (N + 1) - (-1 : ℝ) ^ N|
        = |((-1 : ℝ) ^ (N + 1) - L) - ((-1 : ℝ) ^ N - L)| := by ring_nf
      _ ≤ |(-1 : ℝ) ^ (N + 1) - L| + |(-1 : ℝ) ^ N - L| := abs_sub _ _
  linarith

/--
Case 6b: For `r < -1`, `|r| > 1`, so `|r ^ n| = |r| ^ n → +∞` and hence `r ^ n`
does not converge to any finite real limit.
-/
theorem geometric_sequence_not_convergent_of_lt_neg_one {r : ℝ} (h : r < -1) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have h_abs_gt : 1 < |r| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have h_abs_lim : Filter.Tendsto (fun n : ℕ => |r| ^ n) Filter.atTop (nhds |L|) := by
    simpa [abs_pow] using hL.abs
  exact geometric_sequence_not_convergent_of_one_lt h_abs_gt ⟨|L|, h_abs_lim⟩

-- Zone 5: Primary Target Theorem

/--
Theorem (Convergence of Geometric Sequences): For any real number `r : ℝ`,
the geometric sequence `{r ^ n}` converges to a finite real limit if and only if
`-1 < r ∧ r ≤ 1` (with limit `0` for `|r| < 1` and limit `1` for `r = 1`).
-/
theorem geometric_sequence_converges_iff (r : ℝ) :
    (∃ L : ℝ, Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds L)) ↔
      -1 < r ∧ r ≤ 1 := by
  constructor
  · intro h_conv
    by_contra h_not
    have h_cases : r < -1 ∨ r = -1 ∨ 1 < r := by
      rcases lt_trichotomy r (-1) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr (lt_of_not_ge (fun hle => h_not ⟨hgt, hle⟩)))
    rcases h_cases with hlt | heq | hgt
    · exact geometric_sequence_not_convergent_of_lt_neg_one hlt h_conv
    · subst heq
      exact geometric_sequence_not_convergent_of_neg_one h_conv
    · exact geometric_sequence_not_convergent_of_one_lt hgt h_conv
  · rintro ⟨h_gt, h_le⟩
    rcases eq_or_lt_of_le h_le with rfl | h_lt
    · exact ⟨1, geometric_sequence_tendsto_one⟩
    · have h_abs : |r| < 1 := abs_lt.mpr ⟨h_gt, h_lt⟩
      exact ⟨0, geometric_sequence_tendsto_zero_of_abs_lt_one h_abs⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that both branches of convergence in `geometric_sequence_converges_iff`
are inhabited: `r = 1 / 2` converges to `0`, and `r = 1` converges to `1`.
-/
lemma geometric_sequence_converges_witness :
    (Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0)) ∧
    (Filter.Tendsto (fun n : ℕ => (1 : ℝ) ^ n) Filter.atTop (nhds 1)) := by
  refine ⟨geometric_sequence_tendsto_zero_of_abs_lt_one (by norm_num),
    geometric_sequence_tendsto_one⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.geometric_sequence_converges_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geometric_sequence_converges_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.geometric_sequence_converges_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geometric_sequence_converges_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
