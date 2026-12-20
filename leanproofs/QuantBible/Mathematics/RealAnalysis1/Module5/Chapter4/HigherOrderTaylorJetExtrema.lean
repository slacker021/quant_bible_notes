-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.LocalTaylorPeanoRemainder

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 4 - Extrema and Higher-Order Tests
# Target: Higher-Order Taylor Jet Criterion for Local Extrema
# Markdown Proof: [[Proof of Higher-Order Taylor Jet Criterion for Local Extrema]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 4, Higher-Order Derivative Test)
# Signature Fidelity Note: Formalizes the criterion on an open neighborhood
  `(x₀ - δ, x₀ + δ)` with `δ > 0`, using `local_taylor_peano_remainder` and `taylorPoly`
  from `Module5.Chapter3`. The three propositions (odd order: no extremum; even order with
  positive `n`-th derivative: strict local minimum; even order with negative `n`-th derivative:
  strict local maximum) are proved both individually and as a bundled theorem.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open scoped BigOperators
open Filter Topology
open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 3: Supporting Definitions
-- Reuses `taylorPoly` and `local_taylor_peano_remainder` from `Module5.Chapter3`.

-- Zone 4: Helper Lemmas
private lemma taylorPoly_eq_const_add_top
    (f : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n) (x₀ x : ℝ)
    (h_vanish : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0) :
    taylorPoly f n x₀ x =
      f x₀ + (iteratedDeriv n f x₀ / (Nat.factorial n : ℝ)) * (x - x₀) ^ n := by
  unfold taylorPoly
  rw [Finset.sum_range_succ]
  have hlow :
      ∑ k ∈ Finset.range n, (iteratedDeriv k f x₀ / (Nat.factorial k : ℝ)) * (x - x₀) ^ k = f x₀ := by
    rw [Finset.sum_eq_single 0]
    · simp [iteratedDeriv_zero]
    · intro k hk hne
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hk_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
      simp [h_vanish k hk_ge hk_lt]
    · intro h
      exact absurd (Finset.mem_range.mpr hn) h
  rw [hlow]

private lemma exists_sign_preserving_radius
    (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (h_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (h_vanish : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (h_nonzero : iteratedDeriv n f x₀ ≠ 0) :
    ∃ δ₀ ∈ Set.Ioo 0 δ,
      ∀ x, x ≠ x₀ → |x - x₀| < δ₀ →
        let α := (f x - taylorPoly f n x₀ x) / (x - x₀) ^ n
        let C := iteratedDeriv n f x₀ / (Nat.factorial n : ℝ)
        f x - f x₀ = (x - x₀) ^ n * (C + α) ∧
        (0 < iteratedDeriv n f x₀ → 0 < C + α) ∧
        (iteratedDeriv n f x₀ < 0 → C + α < 0) := by
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have h_peano := local_taylor_peano_remainder n (by omega) f (x₀ - δ) (x₀ + δ) x₀ hx₀ h_diff
  let C : ℝ := iteratedDeriv n f x₀ / (Nat.factorial n : ℝ)
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have hC_ne : C ≠ 0 := div_ne_zero h_nonzero (ne_of_gt hfac_pos)
  have hε_pos : 0 < |C| / 2 := by positivity
  have h_ev := Metric.tendsto_nhds.mp h_peano (|C| / 2) hε_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_ev
  refine ⟨min (δ₁ / 2) (δ / 2), ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, ?_⟩
  intro x hx_ne hx_abs
  have hx_dist : dist x x₀ < δ₁ := by
    rw [Real.dist_eq]
    have h1 : |x - x₀| < δ₁ / 2 := lt_of_lt_of_le hx_abs (min_le_left _ _)
    linarith
  have hα_lt : |(f x - taylorPoly f n x₀ x) / (x - x₀) ^ n| < |C| / 2 := by
    have h := hδ₁ hx_dist (Set.mem_compl_singleton_iff.mpr hx_ne)
    rw [Real.dist_eq, sub_zero] at h
    exact h
  have h_pow_ne : (x - x₀) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hx_ne)
  have h_poly := taylorPoly_eq_const_add_top f n (by omega) x₀ x h_vanish
  refine ⟨?_, ?_, ?_⟩
  · calc f x - f x₀
        = (taylorPoly f n x₀ x - f x₀) + (f x - taylorPoly f n x₀ x) := by ring
      _ = (x - x₀) ^ n * (iteratedDeriv n f x₀ / (Nat.factorial n : ℝ)) +
            (x - x₀) ^ n * ((f x - taylorPoly f n x₀ x) / (x - x₀) ^ n) := by
          rw [h_poly, mul_div_cancel₀ _ h_pow_ne]
          ring
      _ = (x - x₀) ^ n * (iteratedDeriv n f x₀ / (Nat.factorial n : ℝ) +
            (f x - taylorPoly f n x₀ x) / (x - x₀) ^ n) := by ring
  · intro hpos
    have hC_pos : 0 < C := div_pos hpos hfac_pos
    have hbound := abs_lt.mp hα_lt
    rw [abs_of_pos hC_pos] at hbound
    linarith
  · intro hneg
    have hC_neg : C < 0 := div_neg_of_neg_of_pos hneg hfac_pos
    have hbound := abs_lt.mp hα_lt
    rw [abs_of_neg hC_neg] at hbound
    linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
**Higher-Order Taylor Jet Criterion (Proposition 1: Odd Order).**
If `n ≥ 2` is odd, `f'(x₀) = ... = f^{(n-1)}(x₀) = 0`, and `f^{(n)}(x₀) ≠ 0`,
then `x₀` is neither a local minimum nor a local maximum of `f`.
-/
theorem higher_order_taylor_jet_odd_no_extremum
    (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n)
    (f : ℝ → ℝ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (h_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (h_vanish : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (h_nonzero : iteratedDeriv n f x₀ ≠ 0) :
    ¬ IsLocalMin f x₀ ∧ ¬ IsLocalMax f x₀ := by
  obtain ⟨δ₀, ⟨hδ₀_pos, _⟩, hδ₀⟩ :=
    exists_sign_preserving_radius n hn f x₀ δ hδ h_diff h_vanish h_nonzero
  have h_pos_side : ∀ r, 0 < r → r < δ₀ →
      let α := (f (x₀ + r) - taylorPoly f n x₀ (x₀ + r)) / ((x₀ + r) - x₀) ^ n
      let C := iteratedDeriv n f x₀ / (Nat.factorial n : ℝ)
      f (x₀ + r) - f x₀ = r ^ n * (C + α) ∧
      (0 < iteratedDeriv n f x₀ → 0 < C + α) ∧
      (iteratedDeriv n f x₀ < 0 → C + α < 0) := by
    intro r hr_pos hr_lt
    have h := hδ₀ (x₀ + r) (by linarith) (by simpa [abs_of_pos hr_pos] using hr_lt)
    simpa [add_sub_cancel_left] using h
  have h_neg_side : ∀ r, 0 < r → r < δ₀ →
      let α := (f (x₀ - r) - taylorPoly f n x₀ (x₀ - r)) / ((x₀ - r) - x₀) ^ n
      let C := iteratedDeriv n f x₀ / (Nat.factorial n : ℝ)
      f (x₀ - r) - f x₀ = -(r ^ n) * (C + α) ∧
      (0 < iteratedDeriv n f x₀ → 0 < C + α) ∧
      (iteratedDeriv n f x₀ < 0 → C + α < 0) := by
    intro r hr_pos hr_lt
    have hne : x₀ - r ≠ x₀ := by linarith
    have habs : |(x₀ - r) - x₀| < δ₀ := by
      have : (x₀ - r) - x₀ = -r := by ring
      rw [this, abs_neg, abs_of_pos hr_pos]
      exact hr_lt
    have h := hδ₀ (x₀ - r) hne habs
    have hpow : (-r) ^ n = -(r ^ n) := hodd.neg_pow r
    refine ⟨?_, h.2.1, h.2.2⟩
    have heq := h.1
    rw [show (x₀ - r) - x₀ = -r by ring] at heq ⊢
    rw [heq, hpow, neg_mul]
  constructor
  · intro hmin
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
    obtain ⟨η, hη_pos, hη⟩ := hmin
    let r : ℝ := min (δ₀ / 2) (η / 2)
    have hr_pos : 0 < r := by positivity
    have hr_lt_δ₀ : r < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr_lt_η : r < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h_dist_pos : dist (x₀ + r) x₀ < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr_lt_η
    have h_dist_neg : dist (x₀ - r) x₀ < η := by
      rw [Real.dist_eq]
      have : (x₀ - r) - x₀ = -r := by ring
      rw [this, abs_neg, abs_of_pos hr_pos]; exact hr_lt_η
    have hpow_pos : 0 < r ^ n := pow_pos hr_pos n
    rcases lt_or_gt_of_ne h_nonzero with hneg | hpos
    · have ⟨heq, _, hsgn⟩ := h_pos_side r hr_pos hr_lt_δ₀
      have hle : f x₀ ≤ f (x₀ + r) := hη h_dist_pos
      have : f (x₀ + r) - f x₀ < 0 := by rw [heq]; exact mul_neg_of_pos_of_neg hpow_pos (hsgn hneg)
      linarith
    · have ⟨heq, hsgn, _⟩ := h_neg_side r hr_pos hr_lt_δ₀
      have hle : f x₀ ≤ f (x₀ - r) := hη h_dist_neg
      have : f (x₀ - r) - f x₀ < 0 := by
        rw [heq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpow_pos) (hsgn hpos)
      linarith
  · intro hmax
    rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
    obtain ⟨η, hη_pos, hη⟩ := hmax
    let r : ℝ := min (δ₀ / 2) (η / 2)
    have hr_pos : 0 < r := by positivity
    have hr_lt_δ₀ : r < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr_lt_η : r < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h_dist_pos : dist (x₀ + r) x₀ < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr_lt_η
    have h_dist_neg : dist (x₀ - r) x₀ < η := by
      rw [Real.dist_eq]
      have : (x₀ - r) - x₀ = -r := by ring
      rw [this, abs_neg, abs_of_pos hr_pos]; exact hr_lt_η
    have hpow_pos : 0 < r ^ n := pow_pos hr_pos n
    rcases lt_or_gt_of_ne h_nonzero with hneg | hpos
    · have ⟨heq, _, hsgn⟩ := h_neg_side r hr_pos hr_lt_δ₀
      have hle : f (x₀ - r) ≤ f x₀ := hη h_dist_neg
      have : 0 < f (x₀ - r) - f x₀ := by
        rw [heq]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpow_pos) (hsgn hneg)
      linarith
    · have ⟨heq, hsgn, _⟩ := h_pos_side r hr_pos hr_lt_δ₀
      have hle : f (x₀ + r) ≤ f x₀ := hη h_dist_pos
      have : 0 < f (x₀ + r) - f x₀ := by rw [heq]; exact mul_pos hpow_pos (hsgn hpos)
      linarith

/--
**Higher-Order Taylor Jet Criterion (Proposition 2: Even Order, Positive).**
If `n ≥ 2` is even, `f'(x₀) = ... = f^{(n-1)}(x₀) = 0`, and `f^{(n)}(x₀) > 0`,
then `x₀` is a strict local minimum of `f`.
-/
theorem higher_order_taylor_jet_even_pos_strict_local_min
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (f : ℝ → ℝ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (h_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (h_vanish : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (h_pos : 0 < iteratedDeriv n f x₀) :
    ∃ δ₀ ∈ Set.Ioo 0 δ, ∀ x, x ≠ x₀ → |x - x₀| < δ₀ → f x₀ < f x := by
  obtain ⟨δ₀, hδ₀_mem, hδ₀⟩ :=
    exists_sign_preserving_radius n hn f x₀ δ hδ h_diff h_vanish (ne_of_gt h_pos)
  refine ⟨δ₀, hδ₀_mem, fun x hx_ne hx_abs => ?_⟩
  obtain ⟨heq, hsgn, _⟩ := hδ₀ x hx_ne hx_abs
  have hpow_pos : 0 < (x - x₀) ^ n := heven.pow_pos (sub_ne_zero.mpr hx_ne)
  have hmul : 0 < f x - f x₀ := by rw [heq]; exact mul_pos hpow_pos (hsgn h_pos)
  linarith

/--
**Higher-Order Taylor Jet Criterion (Proposition 3: Even Order, Negative).**
If `n ≥ 2` is even, `f'(x₀) = ... = f^{(n-1)}(x₀) = 0`, and `f^{(n)}(x₀) < 0`,
then `x₀` is a strict local maximum of `f`.
-/
theorem higher_order_taylor_jet_even_neg_strict_local_max
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (f : ℝ → ℝ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (h_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (h_vanish : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (h_neg : iteratedDeriv n f x₀ < 0) :
    ∃ δ₀ ∈ Set.Ioo 0 δ, ∀ x, x ≠ x₀ → |x - x₀| < δ₀ → f x < f x₀ := by
  obtain ⟨δ₀, hδ₀_mem, hδ₀⟩ :=
    exists_sign_preserving_radius n hn f x₀ δ hδ h_diff h_vanish (ne_of_lt h_neg)
  refine ⟨δ₀, hδ₀_mem, fun x hx_ne hx_abs => ?_⟩
  obtain ⟨heq, _, hsgn⟩ := hδ₀ x hx_ne hx_abs
  have hpow_pos : 0 < (x - x₀) ^ n := heven.pow_pos (sub_ne_zero.mpr hx_ne)
  have hmul : f x - f x₀ < 0 := by rw [heq]; exact mul_neg_of_pos_of_neg hpow_pos (hsgn h_neg)
  linarith

/--
**Higher-Order Taylor Jet Criterion for Local Extrema (Bundled Theorem).**
Combines Propositions 1, 2, and 3.
-/
theorem higher_order_taylor_jet_extrema
    (n : ℕ) (hn : 2 ≤ n)
    (f : ℝ → ℝ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (h_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (h_vanish : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (h_nonzero : iteratedDeriv n f x₀ ≠ 0) :
    (Odd n → ¬ IsLocalMin f x₀ ∧ ¬ IsLocalMax f x₀) ∧
    (Even n → 0 < iteratedDeriv n f x₀ →
      ∃ δ₀ ∈ Set.Ioo 0 δ, ∀ x, x ≠ x₀ → |x - x₀| < δ₀ → f x₀ < f x) ∧
    (Even n → iteratedDeriv n f x₀ < 0 →
      ∃ δ₀ ∈ Set.Ioo 0 δ, ∀ x, x ≠ x₀ → |x - x₀| < δ₀ → f x < f x₀) :=
  ⟨fun hodd =>
      higher_order_taylor_jet_odd_no_extremum n hn hodd f x₀ δ hδ h_diff h_vanish h_nonzero,
   fun heven hpos =>
      higher_order_taylor_jet_even_pos_strict_local_min n hn heven f x₀ δ hδ h_diff h_vanish hpos,
   fun heven hneg =>
      higher_order_taylor_jet_even_neg_strict_local_max n hn heven f x₀ δ hδ h_diff h_vanish hneg⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `higher_order_taylor_jet_extrema` are jointly satisfiable
with `n = 2`, `f x = x ^ 2`, `x₀ = 0`, and `δ = 1`.
-/
lemma higher_order_taylor_jet_extrema_witness :
    ∃ (n : ℕ) (f : ℝ → ℝ) (x₀ δ : ℝ),
      2 ≤ n ∧
      0 < δ ∧
      (∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ))) ∧
      (∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0) ∧
      iteratedDeriv n f x₀ ≠ 0 := by
  refine ⟨2, fun x => x ^ 2, 0, 1, by omega, by norm_num, ?_, ?_, ?_⟩
  · intro k _
    have hcd : ContDiff ℝ ⊤ (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
    exact (hcd.differentiable_iteratedDeriv k (by simp)).differentiableOn
  · intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    rw [iteratedDeriv_one]
    have hd : deriv (fun x : ℝ => x ^ 2) = fun x : ℝ => 2 * x := by
      ext x
      have := (hasDerivAt_pow 2 x).deriv
      simp
    rw [hd]
    norm_num
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun x : ℝ => x ^ 2) = fun x : ℝ => 2 * x := by
      ext x
      have := (hasDerivAt_pow 2 x).deriv
      simp
    rw [hd]
    have hd2 : deriv (fun x : ℝ => 2 * x) 0 = 2 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).deriv
      simp
    rw [hd2]
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.higher_order_taylor_jet_odd_no_extremum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_taylor_jet_odd_no_extremum

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.higher_order_taylor_jet_even_pos_strict_local_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_taylor_jet_even_pos_strict_local_min

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.higher_order_taylor_jet_even_neg_strict_local_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_taylor_jet_even_neg_strict_local_max

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.higher_order_taylor_jet_extrema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_taylor_jet_extrema

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.higher_order_taylor_jet_extrema_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_taylor_jet_extrema_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
