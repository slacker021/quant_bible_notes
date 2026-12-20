-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.MeanInequalities

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Convex Functions and Classical Inequalities
# Target: Theorem: Hölder's Discrete Summation Inequality
# Markdown Proof: [[Proof of Hölder's Discrete Summation Inequality]]
# Primary Source: G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., 1952,
  Theorem 11 (ISBN: 978-0521358804)
# Signature Fidelity Note: Formalizes both branches of Hölder's discrete summation inequality
  for conjugate exponents `p, q : ℝ` satisfying `1 / p + 1 / q = 1`:
  1. Standard case (`p > 1`, `x_i, y_i ≥ 0`):
     `∑ i ∈ s, x i * y i ≤ (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q)`.
  2. Reverse case (`p < 1`, `p ≠ 0`, `s.Nonempty`, `x_i, y_i > 0`):
     `(∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) ≤ ∑ i ∈ s, x i * y i`.
  Additional Lean-only technical typeclasses: None (uses `Finset ι` with standard `Classical`
  instances from Mathlib).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 3: Supporting Helper Lemmas (Internal Derivation)
/--
Reverse Hölder's discrete inequality for the regime `0 < p < 1`, derived from the
standard `p' > 1` Hölder inequality via the conjugate pair `p' = 1 / p`, `q' = 1 / (1 - p)`.
-/
private lemma holders_discrete_reverse_of_pos_lt_one
    {ι : Type*}
    (s : Finset ι)
    (hs : s.Nonempty)
    (x y : ι → ℝ)
    (p q : ℝ)
    (hp0 : 0 < p)
    (hp1 : p < 1)
    (hpq : 1 / p + 1 / q = 1)
    (hx : ∀ i ∈ s, 0 < x i)
    (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) ≤
      ∑ i ∈ s, x i * y i := by
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hq_inv : 1 / q = -(1 - p) / p := by
    have : 1 / q = 1 - 1 / p := by linarith
    rw [this]
    field_simp [hp_ne]
    ring
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, div_zero] at hq_inv
    have h_neg : -(1 - p) / p < 0 := div_neg_of_neg_of_pos (by linarith) hp0
    linarith
  have h_holder_conj : (1 / p).HolderConjugate (1 / (1 - p)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [one_div, inv_inv]
      ring
    · exact div_pos zero_lt_one hp0
    · exact div_pos zero_lt_one h1mp_pos
  let a : ι → ℝ := fun i => (x i * y i) ^ p
  let b : ι → ℝ := fun i => y i ^ (-p)
  have h_std := Real.inner_le_Lp_mul_Lq s a b h_holder_conj
  have h_lhs : ∑ i ∈ s, a i * b i = ∑ i ∈ s, x i ^ p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hxi : 0 < x i := hx i hi
    have hyi : 0 < y i := hy i hi
    simp only [a, b]
    rw [Real.mul_rpow hxi.le hyi.le, mul_assoc, ← Real.rpow_add hyi, add_neg_cancel,
      Real.rpow_zero, mul_one]
  have h_rhs1 : ∑ i ∈ s, |a i| ^ (1 / p) = ∑ i ∈ s, x i * y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hxy : 0 ≤ x i * y i := mul_nonneg (hx i hi).le (hy i hi).le
    simp only [a]
    rw [abs_of_nonneg (Real.rpow_nonneg hxy p), ← Real.rpow_mul hxy,
      mul_one_div_cancel hp_ne, Real.rpow_one]
  have h_rhs2 : ∑ i ∈ s, |b i| ^ (1 / (1 - p)) = ∑ i ∈ s, y i ^ q := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hyi : 0 < y i := hy i hi
    simp only [b]
    rw [abs_of_nonneg (Real.rpow_nonneg hyi.le (-p)), ← Real.rpow_mul hyi.le]
    congr 1
    have hq_val : q = -p / (1 - p) := by
      have : 1 / q = -(1 - p) / p := hq_inv
      field_simp [hq_ne, hp_ne, ne_of_gt h1mp_pos] at this ⊢
      linarith
    rw [hq_val]
    ring
  rw [h_lhs, h_rhs1, h_rhs2] at h_std
  have h_inv_p : 1 / (1 / p) = p := one_div_one_div p
  have h_inv_q : 1 / (1 / (1 - p)) = 1 - p := one_div_one_div (1 - p)
  rw [h_inv_p, h_inv_q] at h_std
  have hS_x_nonneg : 0 ≤ ∑ i ∈ s, x i ^ p :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hx i hi).le p
  have hS_xy_pos : 0 < ∑ i ∈ s, x i * y i :=
    Finset.sum_pos (fun i hi => mul_pos (hx i hi) (hy i hi)) hs
  have hS_y_pos : 0 < ∑ i ∈ s, y i ^ q :=
    Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (hy i hi) q) hs
  have h_pow :
      (∑ i ∈ s, x i ^ p) ^ (1 / p) ≤
        ((∑ i ∈ s, x i * y i) ^ p * (∑ i ∈ s, y i ^ q) ^ (1 - p)) ^ (1 / p) :=
    Real.rpow_le_rpow hS_x_nonneg h_std (div_nonneg zero_le_one hp0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hS_xy_pos.le p) (Real.rpow_nonneg hS_y_pos.le (1 - p)),
    ← Real.rpow_mul hS_xy_pos.le, mul_one_div_cancel hp_ne, Real.rpow_one,
    ← Real.rpow_mul hS_y_pos.le] at h_pow
  have h_exp : (1 - p) * (1 / p) = -(1 / q) := by
    rw [hq_inv]
    ring
  rw [h_exp] at h_pow
  have h_mul :
      (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) ≤
        ((∑ i ∈ s, x i * y i) * (∑ i ∈ s, y i ^ q) ^ (-(1 / q))) *
          (∑ i ∈ s, y i ^ q) ^ (1 / q) :=
    mul_le_mul_of_nonneg_right h_pow (Real.rpow_nonneg hS_y_pos.le (1 / q))
  have h_cancel :
      ((∑ i ∈ s, x i * y i) * (∑ i ∈ s, y i ^ q) ^ (-(1 / q))) *
        (∑ i ∈ s, y i ^ q) ^ (1 / q) =
        ∑ i ∈ s, x i * y i := by
    rw [mul_assoc, ← Real.rpow_add hS_y_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rwa [h_cancel] at h_mul

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Hölder's discrete summation inequality for conjugate exponents `p > 1` and `1 / p + 1 / q = 1`
with nonnegative terms `x i, y i ≥ 0`.
-/
theorem holders_discrete_inequality
    {ι : Type*}
    (s : Finset ι)
    (x y : ι → ℝ)
    (p q : ℝ)
    (hp : 1 < p)
    (hpq : 1 / p + 1 / q = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, x i * y i ≤
      (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) := by
  have hp_pos : 0 < p := by linarith
  have hq_gt_one : 1 < q := by
    have hq_inv : 1 / q = 1 - 1 / p := by linarith
    have h1p_lt : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
    have h1p_pos : 0 < 1 / p := div_pos zero_lt_one hp_pos
    have hq_inv_pos : 0 < 1 / q := by linarith
    have hq_inv_lt : 1 / q < 1 := by linarith
    have hq_pos : 0 < q := one_div_pos.mp hq_inv_pos
    exact (div_lt_one hq_pos).mp hq_inv_lt
  have h_conj : p.HolderConjugate q := by
    refine ⟨?_, hp_pos, by linarith⟩
    simpa only [one_div, inv_one] using hpq
  have h_std := Real.inner_le_Lp_mul_Lq s x y h_conj
  have hx_abs : ∑ i ∈ s, |x i| ^ p = ∑ i ∈ s, x i ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hx i hi)]
  have hy_abs : ∑ i ∈ s, |y i| ^ q = ∑ i ∈ s, y i ^ q :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hy i hi)]
  simpa only [hx_abs, hy_abs] using h_std

/--
Reverse Hölder's discrete summation inequality for conjugate exponents `p < 1`, `p ≠ 0`,
and `1 / p + 1 / q = 1` with strictly positive terms `x i, y i > 0` on a nonempty finite set.
-/
theorem holders_discrete_inequality_reverse
    {ι : Type*}
    (s : Finset ι)
    (hs : s.Nonempty)
    (x y : ι → ℝ)
    (p q : ℝ)
    (hp1 : p < 1)
    (hp_ne : p ≠ 0)
    (hpq : 1 / p + 1 / q = 1)
    (hx : ∀ i ∈ s, 0 < x i)
    (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) ≤
      ∑ i ∈ s, x i * y i := by
  rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
  · -- Case `p < 0`: then `0 < q < 1`, so swap `(x, p)` and `(y, q)`.
    have hq_inv : 1 / q = 1 - 1 / p := by linarith
    have hp_inv_neg : 1 / p < 0 := div_neg_of_pos_of_neg zero_lt_one hp_neg
    have hq_inv_gt : 1 < 1 / q := by linarith
    have hq_pos : 0 < q := one_div_pos.mp (by linarith)
    have hq_lt_one : q < 1 := (one_lt_div hq_pos).mp hq_inv_gt
    have hqp : 1 / q + 1 / p = 1 := by linarith
    have h_swapped :=
      holders_discrete_reverse_of_pos_lt_one s hs y x q p hq_pos hq_lt_one hqp hy hx
    have h_comm_lhs :
        (∑ i ∈ s, y i ^ q) ^ (1 / q) * (∑ i ∈ s, x i ^ p) ^ (1 / p) =
          (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) :=
      mul_comm _ _
    have h_comm_rhs : ∑ i ∈ s, y i * x i = ∑ i ∈ s, x i * y i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rwa [h_comm_lhs, h_comm_rhs] at h_swapped
  · -- Case `0 < p < 1`.
    exact holders_discrete_reverse_of_pos_lt_one s hs x y p q hp_pos hp1 hpq hx hy

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of both `holders_discrete_inequality` and
`holders_discrete_inequality_reverse` are jointly satisfiable on a non-trivial
two-element index set.
-/
lemma holders_discrete_inequality_witness :
    (∃ (s : Finset (Fin 2)) (x y : Fin 2 → ℝ) (p q : ℝ),
      1 < p ∧ 1 / p + 1 / q = 1 ∧ (∀ i ∈ s, 0 ≤ x i) ∧ (∀ i ∈ s, 0 ≤ y i) ∧
      x 0 ≠ x 1 ∧ y 0 ≠ y 1) ∧
    (∃ (s : Finset (Fin 2)) (x y : Fin 2 → ℝ) (p q : ℝ),
      s.Nonempty ∧ p < 1 ∧ p ≠ 0 ∧ 1 / p + 1 / q = 1 ∧
      (∀ i ∈ s, 0 < x i) ∧ (∀ i ∈ s, 0 < y i) ∧
      x 0 ≠ x 1 ∧ y 0 ≠ y 1) := by
  constructor
  · refine ⟨Finset.univ, ![1, 2], ![3, 4], 2, 2, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro i _
      fin_cases i <;> norm_num
    · intro i _
      fin_cases i <;> norm_num
    · norm_num
    · norm_num
  · refine ⟨Finset.univ, ![1, 2], ![3, 4], (1 / 2 : ℝ), (-1 : ℝ), Finset.univ_nonempty,
      by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro i _
      fin_cases i <;> norm_num
    · intro i _
      fin_cases i <;> norm_num
    · norm_num
    · norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.holders_discrete_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holders_discrete_inequality

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.holders_discrete_inequality_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holders_discrete_inequality_reverse

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.holders_discrete_inequality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holders_discrete_inequality_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
