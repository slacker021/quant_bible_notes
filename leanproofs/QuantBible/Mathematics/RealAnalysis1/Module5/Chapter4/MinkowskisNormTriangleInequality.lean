-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.MeanInequalities
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.HoldersDiscreteInequality

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Convex Functions and Classical Inequalities
# Target: Theorem: Minkowski's Norm Triangle Inequality
# Markdown Proof: [[Proof of Minkowski's Norm Triangle Inequality]]
# Primary Source: G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., 1952,
  Theorem 24 (ISBN: 978-0521358804)
# Signature Fidelity Note: Formalizes both branches of Minkowski's discrete norm triangle
  inequality for finite sums indexed by `s : Finset ι`:
  1. Standard case (`1 ≤ p`, `x_i, y_i ≥ 0`):
     `(∑ i ∈ s, (x i + y i) ^ p) ^ (1 / p) ≤
       (∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p)`.
  2. Reverse case (`p < 1`, `p ≠ 0`, `s.Nonempty`, `x_i, y_i > 0`):
     `(∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p) ≤
       (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / p)`.
  Additional Lean-only technical typeclasses: None (uses `Finset ι` with standard `Classical`
  instances from Mathlib).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Minkowski's discrete norm triangle inequality for `1 ≤ p` and nonnegative terms
`x i, y i ≥ 0`.
-/
theorem minkowskis_norm_triangle_inequality
    {ι : Type*}
    (s : Finset ι)
    (x y : ι → ℝ)
    (p : ℝ)
    (hp : 1 ≤ p)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p) := by
  have h_std := Real.Lp_add_le s x y hp
  have hxy_abs : ∑ i ∈ s, |x i + y i| ^ p = ∑ i ∈ s, (x i + y i) ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (add_nonneg (hx i hi) (hy i hi))]
  have hx_abs : ∑ i ∈ s, |x i| ^ p = ∑ i ∈ s, x i ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hx i hi)]
  have hy_abs : ∑ i ∈ s, |y i| ^ p = ∑ i ∈ s, y i ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hy i hi)]
  simpa only [hxy_abs, hx_abs, hy_abs] using h_std

/--
Reverse Minkowski's discrete norm triangle inequality for `p < 1`, `p ≠ 0`, and
strictly positive terms `x i, y i > 0` on a nonempty finite set.
-/
theorem minkowskis_norm_triangle_inequality_reverse
    {ι : Type*}
    (s : Finset ι)
    (hs : s.Nonempty)
    (x y : ι → ℝ)
    (p : ℝ)
    (hp1 : p < 1)
    (hp_ne : p ≠ 0)
    (hx : ∀ i ∈ s, 0 < x i)
    (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / p) := by
  have hpm1_ne : p - 1 ≠ 0 := by linarith
  let q : ℝ := p / (p - 1)
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]
    field_simp [hp_ne, hpm1_ne]
    ring
  let z : ι → ℝ := fun i => (x i + y i) ^ (p - 1)
  have hz : ∀ i ∈ s, 0 < z i := fun i hi =>
    Real.rpow_pos_of_pos (add_pos (hx i hi) (hy i hi)) (p - 1)
  have h_split :
      ∑ i ∈ s, (x i + y i) ^ p =
        (∑ i ∈ s, x i * z i) + ∑ i ∈ s, y i * z i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hxy_pos : 0 < x i + y i := add_pos (hx i hi) (hy i hi)
    dsimp only [z]
    rw [← add_mul]
    have h_eq : (x i + y i) ^ (1 : ℝ) * (x i + y i) ^ (p - 1) = (x i + y i) ^ p := by
      rw [← Real.rpow_add hxy_pos]
      congr 1
      ring
    simpa only [Real.rpow_one] using h_eq.symm
  have h_zq : ∑ i ∈ s, z i ^ q = ∑ i ∈ s, (x i + y i) ^ p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hxy_pos : 0 < x i + y i := add_pos (hx i hi) (hy i hi)
    dsimp only [z, q]
    rw [← Real.rpow_mul hxy_pos.le]
    congr 1
    field_simp [hpm1_ne]
  have hx_holder :=
    holders_discrete_inequality_reverse s hs x z p q hp1 hp_ne hpq hx hz
  have hy_holder :=
    holders_discrete_inequality_reverse s hs y z p q hp1 hp_ne hpq hy hz
  rw [h_zq] at hx_holder hy_holder
  have h_sum_ge :
      ((∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p)) *
          (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / q) ≤
        ∑ i ∈ s, (x i + y i) ^ p := by
    calc
      ((∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p)) *
          (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / q)
        = (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / q) +
            (∑ i ∈ s, y i ^ p) ^ (1 / p) * (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / q) :=
          add_mul _ _ _
      _ ≤ (∑ i ∈ s, x i * z i) + ∑ i ∈ s, y i * z i := add_le_add hx_holder hy_holder
      _ = ∑ i ∈ s, (x i + y i) ^ p := h_split.symm
  set S : ℝ := ∑ i ∈ s, (x i + y i) ^ p
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (add_pos (hx i hi) (hy i hi)) p) hs
  have hS_negq_nonneg : 0 ≤ S ^ (-(1 / q)) :=
    Real.rpow_nonneg hS_pos.le (-(1 / q))
  have h_mul := mul_le_mul_of_nonneg_right h_sum_ge hS_negq_nonneg
  have h_lhs :
      (((∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p)) * S ^ (1 / q)) *
          S ^ (-(1 / q)) =
        (∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p) := by
    rw [mul_assoc, ← Real.rpow_add hS_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have h_rhs : S * S ^ (-(1 / q)) = S ^ (1 / p) := by
    have h_exp : (1 : ℝ) + -(1 / q) = 1 / p := by linarith
    calc
      S * S ^ (-(1 / q)) = S ^ (1 : ℝ) * S ^ (-(1 / q)) := by rw [Real.rpow_one]
      _ = S ^ ((1 : ℝ) + -(1 / q)) := by rw [← Real.rpow_add hS_pos]
      _ = S ^ (1 / p) := by rw [h_exp]
  rwa [h_lhs, h_rhs] at h_mul

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of both `minkowskis_norm_triangle_inequality` and
`minkowskis_norm_triangle_inequality_reverse` are jointly satisfiable on a non-trivial
two-element index set.
-/
lemma minkowskis_norm_triangle_inequality_witness :
    (∃ (s : Finset (Fin 2)) (x y : Fin 2 → ℝ) (p : ℝ),
      1 ≤ p ∧ (∀ i ∈ s, 0 ≤ x i) ∧ (∀ i ∈ s, 0 ≤ y i) ∧
      x 0 ≠ x 1 ∧ y 0 ≠ y 1) ∧
    (∃ (s : Finset (Fin 2)) (x y : Fin 2 → ℝ) (p : ℝ),
      s.Nonempty ∧ p < 1 ∧ p ≠ 0 ∧
      (∀ i ∈ s, 0 < x i) ∧ (∀ i ∈ s, 0 < y i) ∧
      x 0 ≠ x 1 ∧ y 0 ≠ y 1) := by
  constructor
  · refine ⟨Finset.univ, ![1, 2], ![3, 4], 2, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
    · intro i _
      fin_cases i <;> norm_num
    · intro i _
      fin_cases i <;> norm_num
  · refine ⟨Finset.univ, ![1, 2], ![3, 4], (1 / 2 : ℝ), Finset.univ_nonempty,
      by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
    · intro i _
      fin_cases i <;> norm_num
    · intro i _
      fin_cases i <;> norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.minkowskis_norm_triangle_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minkowskis_norm_triangle_inequality

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.minkowskis_norm_triangle_inequality_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minkowskis_norm_triangle_inequality_reverse

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.minkowskis_norm_triangle_inequality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minkowskis_norm_triangle_inequality_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
