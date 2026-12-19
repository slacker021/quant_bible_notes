-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Series
# Target: Theorem: Cauchy Criterion for Convergence
# Markdown Proof: [[Proof of the Cauchy Criterion for Sequences]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Supporting Definitions

/-- A real sequence `x : ℕ → ℝ` converges to a finite limit `A : ℝ`. -/
def CauchyConvergesTo (x : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n → |x n - A| < ε

/-- A real sequence `x : ℕ → ℝ` is convergent if it converges to some real limit. -/
def IsConvergent (x : ℕ → ℝ) : Prop :=
  ∃ A : ℝ, CauchyConvergesTo x A

/-- A real sequence `x : ℕ → ℝ` is a Cauchy sequence. -/
def IsCauchy (x : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N < n → N < m → |x n - x m| < ε

-- Zone 4: Supporting Helper Lemma (Boundedness of Cauchy Sequences)

/-- Every Cauchy sequence of real numbers is bounded. -/
lemma cauchy_bounded (x : ℕ → ℝ) (h_cauchy : IsCauchy x) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |x n| ≤ M := by
  obtain ⟨N₀, hN₀⟩ := h_cauchy 1 (by norm_num)
  have h_tail : ∀ n : ℕ, N₀ < n → |x n| < |x (N₀ + 1)| + 1 := by
    intro n hn
    have h_diff : |x n - x (N₀ + 1)| < 1 := hN₀ n (N₀ + 1) hn (Nat.lt_succ_self N₀)
    have h_tri : |x n| ≤ |x n - x (N₀ + 1)| + |x (N₀ + 1)| := by
      have h_eq : x n = (x n - x (N₀ + 1)) + x (N₀ + 1) := by ring
      calc |x n| = |(x n - x (N₀ + 1)) + x (N₀ + 1)| := by rw [← h_eq]
        _ ≤ |x n - x (N₀ + 1)| + |x (N₀ + 1)| := abs_add_le _ _
    linarith
  let F : Finset ℝ := (Finset.range (N₀ + 1)).image (fun k => |x k|)
  let M : ℝ := max (|x (N₀ + 1)| + 1) (F.sup' ⟨|x 0|, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N₀))⟩ id)
  refine ⟨M, ?_, ?_⟩
  · have h_pos : 0 < |x (N₀ + 1)| + 1 := by linarith [abs_nonneg (x (N₀ + 1))]
    exact lt_of_lt_of_le h_pos (le_max_left _ _)
  · intro n
    by_cases hn : N₀ < n
    · exact le_trans (le_of_lt (h_tail n hn)) (le_max_left _ _)
    · push_neg at hn
      have h_mem : |x n| ∈ F := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      have h_le : |x n| ≤ F.sup' ⟨|x 0|, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N₀))⟩ id :=
        Finset.le_sup' id h_mem
      exact le_trans h_le (le_max_right _ _)

-- Zone 5: Primary Target Theorem (Cauchy Criterion for Convergence)

/--
Theorem: Cauchy Criterion for Convergence.
A sequence of real numbers converges if and only if it is a Cauchy sequence.
-/
theorem cauchy_criterion_sequences (x : ℕ → ℝ) :
    IsConvergent x ↔ IsCauchy x := by
  constructor
  · -- Necessity: convergent implies Cauchy.
    rintro ⟨A, hA⟩ ε hε
    obtain ⟨N, hN⟩ := hA (ε / 2) (by linarith)
    refine ⟨N, ?_⟩
    intro n m hn hm
    have h_eq : x n - x m = (x n - A) + (A - x m) := by ring
    have h_tri : |x n - x m| ≤ |x n - A| + |x m - A| := by
      calc |x n - x m| = |(x n - A) + (A - x m)| := by rw [← h_eq]
        _ ≤ |x n - A| + |A - x m| := abs_add_le _ _
        _ = |x n - A| + |x m - A| := by rw [abs_sub_comm A (x m)]
    have h_n : |x n - A| < ε / 2 := hN n hn
    have h_m : |x m - A| < ε / 2 := hN m hm
    linarith
  · -- Sufficiency: Cauchy implies convergent (via tail suprema and their infimum).
    intro h_cauchy
    obtain ⟨M, hM_pos, hM⟩ := cauchy_bounded x h_cauchy
    have _ := hM_pos
    let S : ℕ → Set ℝ := fun n => {y : ℝ | ∃ k : ℕ, n ≤ k ∧ y = x k}
    have hS_ne : ∀ n : ℕ, (S n).Nonempty := fun n => ⟨x n, n, le_rfl, rfl⟩
    have hS_bdd : ∀ n : ℕ, BddAbove (S n) := by
      intro n
      refine ⟨M, ?_⟩
      rintro y ⟨k, _, rfl⟩
      exact le_trans (le_abs_self (x k)) (hM k)
    let s : ℕ → ℝ := fun n => sSup (S n)
    have hs_lub : ∀ n : ℕ, IsLUB (S n) (s n) := fun n => isLUB_csSup (hS_ne n) (hS_bdd n)
    let T : Set ℝ := Set.range s
    have hT_ne : T.Nonempty := ⟨s 0, 0, rfl⟩
    have hT_bdd : BddBelow T := by
      refine ⟨-M, ?_⟩
      rintro y ⟨m, rfl⟩
      have h_low : -M ≤ x m := neg_le_of_abs_le (hM m)
      have h_mem : x m ∈ S m := ⟨m, le_rfl, rfl⟩
      exact le_trans h_low ((hs_lub m).1 h_mem)
    let L : ℝ := sInf T
    have hL_glb : IsGLB T L := isGLB_csInf hT_ne hT_bdd
    refine ⟨L, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy (ε / 2) (by linarith)
    refine ⟨N, ?_⟩
    intro n hn
    have h_upper : L ≤ x n + ε / 2 := by
      have h_s_le : s (N + 1) ≤ x n + ε / 2 := by
        apply (hs_lub (N + 1)).2
        rintro y ⟨k, hk, rfl⟩
        have hkN : N < k := lt_of_lt_of_le (Nat.lt_succ_self N) hk
        have h_diff : |x n - x k| < ε / 2 := hN n k hn hkN
        have h_abs : x k - x n < ε / 2 := by
          rw [abs_sub_comm] at h_diff
          exact lt_of_le_of_lt (le_abs_self _) h_diff
        linarith
      exact le_trans (hL_glb.1 ⟨N + 1, rfl⟩) h_s_le
    have h_lower : x n - ε / 2 ≤ L := by
      apply hL_glb.2
      rintro y ⟨m, rfl⟩
      let r : ℕ := max m (N + 1)
      have hr_m : m ≤ r := le_max_left m (N + 1)
      have hr_N : N < r := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right m (N + 1))
      have h_xr_le : x r ≤ s m := (hs_lub m).1 ⟨r, hr_m, rfl⟩
      have h_diff : |x n - x r| < ε / 2 := hN n r hn hr_N
      have h_abs : x n - x r < ε / 2 := lt_of_le_of_lt (le_abs_self _) h_diff
      linarith
    have h_abs : |x n - L| ≤ ε / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `IsCauchy` and `IsConvergent` are jointly satisfied by a non-constant
real sequence `x n = 1 / (n + 1)`.
-/
lemma cauchy_criterion_sequences_witness :
    ∃ x : ℕ → ℝ,
      IsCauchy x ∧
      IsConvergent x ∧
      x 0 ≠ x 1 := by
  let x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have h_conv : IsConvergent x := by
    refine ⟨0, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, ?_⟩
    intro n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sub_zero, abs_of_pos (div_pos one_pos hpos)]
    have h_gt : 1 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      linarith
    exact (div_lt_iff₀ hpos).mpr (by
      have := (div_lt_iff₀ hε).mp h_gt
      linarith)
  refine ⟨x, (cauchy_criterion_sequences x).mp h_conv, h_conv, ?_⟩
  simp only [x]
  norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.cauchy_criterion_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_criterion_sequences

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.cauchy_criterion_sequences_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_criterion_sequences_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
