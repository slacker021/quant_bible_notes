-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.LimitInequalitiesCorollary
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.InequalitiesInvolvingLimits
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Proposition: Inferior and Superior Partial Limits
# Markdown Proof: [[Proof that the Inferior (Superior) Limit is the Smallest (Largest) of its Partial Limits]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Formalizes the bounded real-sequence case using
  `tailSup`, `tailInf`, `limSupReal`, `limInfReal`, and `IsPartialLimit`,
  connecting directly to `squeeze_theorem` and `limit_inequalities_corollary_part2`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Definitions

/-- A real number `M` is a partial limit (subsequential limit) of `x` if there is a
strictly increasing index sequence `φ : ℕ → ℕ` such that `x (φ k) → M`. -/
def IsPartialLimit (x : ℕ → ℝ) (M : ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesTo (fun k => x (φ k)) M

/-- The tail supremum `s_n := sup_{k ≥ n} x_k` in `ℝ`. -/
noncomputable def tailSup (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range fun k => x (n + k))

/-- The tail infimum `i_n := inf_{k ≥ n} x_k` in `ℝ`. -/
noncomputable def tailInf (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (Set.range fun k => x (n + k))

/-- The superior limit `L := inf_n s_n` of a bounded real sequence. -/
noncomputable def limSupReal (x : ℕ → ℝ) : ℝ :=
  sInf (Set.range (tailSup x))

/-- The inferior limit `l := sup_n i_n` of a bounded real sequence. -/
noncomputable def limInfReal (x : ℕ → ℝ) : ℝ :=
  sSup (Set.range (tailInf x))

-- Zone 4: Helper Lemmas

section Helpers

private lemma tail_bddAbove {x : ℕ → ℝ} {M : ℝ} (hM : ∀ n, x n ≤ M) (n : ℕ) :
    BddAbove (Set.range fun k => x (n + k)) :=
  ⟨M, by rintro _ ⟨k, rfl⟩; exact hM (n + k)⟩

private lemma tail_bddBelow {x : ℕ → ℝ} {m : ℝ} (hm : ∀ n, m ≤ x n) (n : ℕ) :
    BddBelow (Set.range fun k => x (n + k)) :=
  ⟨m, by rintro _ ⟨k, rfl⟩; exact hm (n + k)⟩

private lemma le_tailSup {x : ℕ → ℝ} {M : ℝ} (hM : ∀ n, x n ≤ M) {n j : ℕ} (h : n ≤ j) :
    x j ≤ tailSup x n := by
  have hj : j = n + (j - n) := (Nat.add_sub_cancel' h).symm
  rw [tailSup]
  exact le_csSup (tail_bddAbove hM n) ⟨j - n, by dsimp only; rw [← hj]⟩

private lemma tailInf_le {x : ℕ → ℝ} {m : ℝ} (hm : ∀ n, m ≤ x n) {n j : ℕ} (h : n ≤ j) :
    tailInf x n ≤ x j := by
  have hj : j = n + (j - n) := (Nat.add_sub_cancel' h).symm
  rw [tailInf]
  exact csInf_le (tail_bddBelow hm n) ⟨j - n, by dsimp only; rw [← hj]⟩

private lemma tailSup_antitone {x : ℕ → ℝ} {M : ℝ} (hM : ∀ n, x n ≤ M) :
    Antitone (tailSup x) := by
  intro a b hab
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k, rfl⟩
  exact le_tailSup hM (by omega)

private lemma tailInf_monotone {x : ℕ → ℝ} {m : ℝ} (hm : ∀ n, m ≤ x n) :
    Monotone (tailInf x) := by
  intro a b hab
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨k, rfl⟩
  exact tailInf_le hm (by omega)

private lemma tailSup_bddBelow {x : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    BddBelow (Set.range (tailSup x)) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_trans (hm n) (le_tailSup hM (le_refl n))

private lemma tailInf_bddAbove {x : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    BddAbove (Set.range (tailInf x)) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_trans (tailInf_le hm (le_refl n)) (hM n)

private lemma limSupReal_le_tailSup {x : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) (n : ℕ) :
    limSupReal x ≤ tailSup x n :=
  csInf_le (tailSup_bddBelow hm hM) ⟨n, rfl⟩

private lemma tailInf_le_limInfReal {x : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) (n : ℕ) :
    tailInf x n ≤ limInfReal x :=
  le_csSup (tailInf_bddAbove hm hM) ⟨n, rfl⟩

private lemma tailSup_converges_to_limSup {x : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    ConvergesTo (tailSup x) (limSupReal x) := by
  intro ε hε
  have hlt : limSupReal x < limSupReal x + ε := by linarith
  have hex : ∃ y ∈ Set.range (tailSup x), y < limSupReal x + ε :=
    exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  rcases hex with ⟨_, ⟨N, rfl⟩, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h_le : limSupReal x ≤ tailSup x n := limSupReal_le_tailSup hm hM n
  have h_mono : tailSup x n ≤ tailSup x N := tailSup_antitone hM (le_of_lt hn)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma tailInf_converges_to_limInf {x : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    ConvergesTo (tailInf x) (limInfReal x) := by
  intro ε hε
  have hlt : limInfReal x - ε < limInfReal x := by linarith
  have hex : ∃ y ∈ Set.range (tailInf x), limInfReal x - ε < y :=
    exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  rcases hex with ⟨_, ⟨N, rfl⟩, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h_le : tailInf x n ≤ limInfReal x := tailInf_le_limInfReal hm hM n
  have h_mono : tailInf x N ≤ tailInf x n := tailInf_monotone hm (le_of_lt hn)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma exists_tail_gt_tailSup_sub {x : ℕ → ℝ} (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℕ, n ≤ j ∧ tailSup x n - δ < x j := by
  have hlt : tailSup x n - δ < tailSup x n := by linarith
  rcases exists_lt_of_lt_csSup (Set.range_nonempty _) hlt with ⟨_, ⟨k, rfl⟩, hk⟩
  exact ⟨n + k, Nat.le_add_right n k, hk⟩

private lemma exists_tail_lt_tailInf_add {x : ℕ → ℝ} (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℕ, n ≤ j ∧ x j < tailInf x n + δ := by
  have hlt : tailInf x n < tailInf x n + δ := by linarith
  rcases exists_lt_of_csInf_lt (Set.range_nonempty _) hlt with ⟨_, ⟨k, rfl⟩, hk⟩
  exact ⟨n + k, Nat.le_add_right n k, hk⟩

private lemma convergesTo_comp_strictMono {x : ℕ → ℝ} {A : ℝ}
    (hx : ConvergesTo x A) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvergesTo (fun k => x (φ k)) A := by
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk => hN (φ k) (lt_of_lt_of_le hk (hφ.id_le k))⟩

end Helpers

-- Zone 5: Primary Target Theorems

section InferiorAndSuperiorPartialLimits

/-- Proposition 1 (limsup): For a bounded real sequence `x`, its superior limit
`limSupReal x` is a partial limit of `x`. -/
theorem limSupReal_is_partial_limit
    (x : ℕ → ℝ) (m M : ℝ)
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    IsPartialLimit x (limSupReal x) := by
  have hconv := tailSup_converges_to_limSup hm hM
  have hN_exists : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N < n →
      |tailSup x n - limSupReal x| < 1 / (2 * (k + 1 : ℝ)) := by
    intro k
    have hk_pos : 0 < (1 : ℝ) / (2 * (k + 1 : ℝ)) := by positivity
    exact hconv _ hk_pos
  choose N hN using hN_exists
  have hstep : ∀ (k : ℕ) (prev : ℕ),
      ∃ j : ℕ, max (N k + 1) (prev + 1) ≤ j ∧
        tailSup x (max (N k + 1) (prev + 1)) - 1 / (2 * (k + 1 : ℝ)) < x j ∧
        x j ≤ tailSup x (max (N k + 1) (prev + 1)) := by
    intro k prev
    set n₀ := max (N k + 1) (prev + 1)
    have hδ : 0 < (1 : ℝ) / (2 * (k + 1 : ℝ)) := by positivity
    rcases exists_tail_gt_tailSup_sub (x := x) n₀ hδ with ⟨j, hj_ge, hj_gt⟩
    exact ⟨j, hj_ge, hj_gt, le_tailSup hM hj_ge⟩
  choose step hstep_ge hstep_gt hstep_le using hstep
  let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev => step (k + 1) prev)
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ ?_
    intro k
    have hge := hstep_ge (k + 1) (φ k)
    have h1 : φ k + 1 ≤ max (N (k + 1) + 1) (φ k + 1) := le_max_right _ _
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_trans h1 hge)
  have hφ_bound : ∀ k : ℕ, |x (φ k) - limSupReal x| < 1 / (k + 1 : ℝ) := by
    intro k
    cases k with
    | zero =>
      have h1 : max (N 0 + 1) 1 > N 0 := lt_of_lt_of_le (Nat.lt_succ_self (N 0)) (le_max_left _ _)
      have hs := abs_lt.mp (hN 0 _ h1)
      have hgt := hstep_gt 0 0
      have hle := hstep_le 0 0
      change |x (step 0 0) - limSupReal x| < 1 / (0 + 1 : ℝ)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    | succ k =>
      have h1 : max (N (k + 1) + 1) (φ k + 1) > N (k + 1) :=
        lt_of_lt_of_le (Nat.lt_succ_self (N (k + 1))) (le_max_left _ _)
      have hs := abs_lt.mp (hN (k + 1) _ h1)
      have hgt := hstep_gt (k + 1) (φ k)
      have hle := hstep_le (k + 1) (φ k)
      have hdouble : (1 : ℝ) / (2 * (k + 1 + 1 : ℝ)) + 1 / (2 * (k + 1 + 1 : ℝ)) = 1 / (k + 1 + 1 : ℝ) := by
        rw [one_div, ← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul, one_div]
      change |x (step (k + 1) (φ k)) - limSupReal x| < 1 / (↑(k + 1) + 1 : ℝ)
      push_cast at hs hgt hle ⊢
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨φ, hφ_strict, ?_⟩
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hk_gt : 1 / ε < (k + 1 : ℝ) := by
    have : (K : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (by omega : K < k + 1)
    linarith
  have h1 : (1 : ℝ) / (k + 1 : ℝ) < ε := by
    have hpos : (0 : ℝ) < k + 1 := by positivity
    have hmul : (1 : ℝ) < ε * (k + 1) := by
      have := mul_lt_mul_of_pos_left hk_gt hε
      rw [mul_one_div_cancel (ne_of_gt hε)] at this
      exact this
    rw [div_lt_iff₀ hpos]
    exact hmul
  exact lt_trans (hφ_bound k) h1

/-- Proposition 1 (liminf): For a bounded real sequence `x`, its inferior limit
`limInfReal x` is a partial limit of `x`. -/
theorem limInfReal_is_partial_limit
    (x : ℕ → ℝ) (m M : ℝ)
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    IsPartialLimit x (limInfReal x) := by
  have hconv := tailInf_converges_to_limInf hm hM
  have hN_exists : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N < n →
      |tailInf x n - limInfReal x| < 1 / (2 * (k + 1 : ℝ)) := by
    intro k
    have hk_pos : 0 < (1 : ℝ) / (2 * (k + 1 : ℝ)) := by positivity
    exact hconv _ hk_pos
  choose N hN using hN_exists
  have hstep : ∀ (k : ℕ) (prev : ℕ),
      ∃ j : ℕ, max (N k + 1) (prev + 1) ≤ j ∧
        tailInf x (max (N k + 1) (prev + 1)) ≤ x j ∧
        x j < tailInf x (max (N k + 1) (prev + 1)) + 1 / (2 * (k + 1 : ℝ)) := by
    intro k prev
    set n₀ := max (N k + 1) (prev + 1)
    have hδ : 0 < (1 : ℝ) / (2 * (k + 1 : ℝ)) := by positivity
    rcases exists_tail_lt_tailInf_add (x := x) n₀ hδ with ⟨j, hj_ge, hj_lt⟩
    exact ⟨j, hj_ge, tailInf_le hm hj_ge, hj_lt⟩
  choose step hstep_ge hstep_le hstep_lt using hstep
  let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev => step (k + 1) prev)
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ ?_
    intro k
    have hge := hstep_ge (k + 1) (φ k)
    have h1 : φ k + 1 ≤ max (N (k + 1) + 1) (φ k + 1) := le_max_right _ _
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_trans h1 hge)
  have hφ_bound : ∀ k : ℕ, |x (φ k) - limInfReal x| < 1 / (k + 1 : ℝ) := by
    intro k
    cases k with
    | zero =>
      have h1 : max (N 0 + 1) 1 > N 0 := lt_of_lt_of_le (Nat.lt_succ_self (N 0)) (le_max_left _ _)
      have hs := abs_lt.mp (hN 0 _ h1)
      have hle := hstep_le 0 0
      have hlt := hstep_lt 0 0
      change |x (step 0 0) - limInfReal x| < 1 / (0 + 1 : ℝ)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    | succ k =>
      have h1 : max (N (k + 1) + 1) (φ k + 1) > N (k + 1) :=
        lt_of_lt_of_le (Nat.lt_succ_self (N (k + 1))) (le_max_left _ _)
      have hs := abs_lt.mp (hN (k + 1) _ h1)
      have hle := hstep_le (k + 1) (φ k)
      have hlt := hstep_lt (k + 1) (φ k)
      have hdouble : (1 : ℝ) / (2 * (k + 1 + 1 : ℝ)) + 1 / (2 * (k + 1 + 1 : ℝ)) = 1 / (k + 1 + 1 : ℝ) := by
        rw [one_div, ← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul, one_div]
      change |x (step (k + 1) (φ k)) - limInfReal x| < 1 / (↑(k + 1) + 1 : ℝ)
      push_cast at hs hle hlt ⊢
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨φ, hφ_strict, ?_⟩
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hk_gt : 1 / ε < (k + 1 : ℝ) := by
    have : (K : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (by omega : K < k + 1)
    linarith
  have h1 : (1 : ℝ) / (k + 1 : ℝ) < ε := by
    have hpos : (0 : ℝ) < k + 1 := by positivity
    have hmul : (1 : ℝ) < ε * (k + 1) := by
      have := mul_lt_mul_of_pos_left hk_gt hε
      rw [mul_one_div_cancel (ne_of_gt hε)] at this
      exact this
    rw [div_lt_iff₀ hpos]
    exact hmul
  exact lt_trans (hφ_bound k) h1

/-- Proposition 2 (upper bound): Every partial limit `P` of a bounded sequence `x`
satisfies `P ≤ limSupReal x`. -/
theorem partial_limit_le_limSupReal
    (x : ℕ → ℝ) (m M P : ℝ)
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M)
    (hP : IsPartialLimit x P) :
    P ≤ limSupReal x := by
  rcases hP with ⟨φ, hφ, hconvP⟩
  have hconvS : ConvergesTo (fun k => tailSup x (φ k)) (limSupReal x) :=
    convergesTo_comp_strictMono (tailSup_converges_to_limSup hm hM) hφ
  exact limit_inequalities_corollary_part2
    (fun k => tailSup x (φ k))
    (fun k => x (φ k))
    (limSupReal x) P hconvS hconvP
    ⟨0, fun k _ => le_tailSup hM (le_refl (φ k))⟩

/-- Proposition 2 (lower bound): Every partial limit `P` of a bounded sequence `x`
satisfies `limInfReal x ≤ P`. -/
theorem limInfReal_le_partial_limit
    (x : ℕ → ℝ) (m M P : ℝ)
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M)
    (hP : IsPartialLimit x P) :
    limInfReal x ≤ P := by
  rcases hP with ⟨φ, hφ, hconvP⟩
  have hconvI : ConvergesTo (fun k => tailInf x (φ k)) (limInfReal x) :=
    convergesTo_comp_strictMono (tailInf_converges_to_limInf hm hM) hφ
  exact limit_inequalities_corollary_part2
    (fun k => x (φ k))
    (fun k => tailInf x (φ k))
    P (limInfReal x) hconvP hconvI
    ⟨0, fun k _ => tailInf_le hm (le_refl (φ k))⟩

/-- Main Proposition: For any bounded real sequence `x`, both `limInfReal x` and
`limSupReal x` are partial limits of `x`, and every partial limit `P` of `x` satisfies
`limInfReal x ≤ P ≤ limSupReal x`. -/
theorem inferior_and_superior_partial_limits
    (x : ℕ → ℝ) (m M : ℝ)
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    IsPartialLimit x (limInfReal x) ∧
    IsPartialLimit x (limSupReal x) ∧
    ∀ P : ℝ, IsPartialLimit x P → limInfReal x ≤ P ∧ P ≤ limSupReal x :=
  ⟨limInfReal_is_partial_limit x m M hm hM,
   limSupReal_is_partial_limit x m M hm hM,
   fun P hP => ⟨limInfReal_le_partial_limit x m M P hm hM hP,
                partial_limit_le_limSupReal x m M P hm hM hP⟩⟩

end InferiorAndSuperiorPartialLimits

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/-- Non-vacuity witness using the alternating sequence `x n = (-1)^n`. -/
lemma inferior_and_superior_partial_limits_witness :
    ∃ (x : ℕ → ℝ) (m M : ℝ),
      (∀ n, m ≤ x n) ∧ (∀ n, x n ≤ M) ∧
      IsPartialLimit x (limInfReal x) ∧
      IsPartialLimit x (limSupReal x) ∧
      (∀ P : ℝ, IsPartialLimit x P → limInfReal x ≤ P ∧ P ≤ limSupReal x) := by
  let x : ℕ → ℝ := fun n => (-1 : ℝ) ^ n
  have hm : ∀ n, (-1 : ℝ) ≤ x n := fun n => by
    dsimp [x]
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow]; norm_num
    · rw [h.neg_one_pow]
  have hM : ∀ n, x n ≤ (1 : ℝ) := fun n => by
    dsimp [x]
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow]
    · rw [h.neg_one_pow]; norm_num
  have h := inferior_and_superior_partial_limits x (-1) 1 hm hM
  exact ⟨x, -1, 1, hm, hM, h.1, h.2.1, h.2.2⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.inferior_and_superior_partial_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inferior_and_superior_partial_limits

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.inferior_and_superior_partial_limits_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inferior_and_superior_partial_limits_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
