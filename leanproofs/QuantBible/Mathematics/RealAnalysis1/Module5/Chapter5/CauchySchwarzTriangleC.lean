-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 5 - Complex-Valued Functions and Differentiation
# Target: Proposition 1 & 2: Cauchy-Schwarz and Triangle Inequalities in ℂ
# Markdown Proof: [[Proof of Cauchy-Schwarz and Triangle Inequalities in C]]
# Primary Source: W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 1.35 & Theorem 1.33 (ISBN: 978-0070542358)
# Signature Fidelity Note: Formalizes both propositions on `ℂ`:
  1. `cauchy_schwarz_c`: `‖∑ k ∈ s, u k * starRingEnd ℂ (v k)‖ ^ 2 ≤
       (∑ k ∈ s, ‖u k‖ ^ 2) * (∑ k ∈ s, ‖v k‖ ^ 2)` for any `s : Finset ι` and `u v : ι → ℂ`.
  2. `cauchy_schwarz_c_eq_iff`: assuming `∃ k ∈ s, v k ≠ 0`, equality holds iff
     `∃ lam : ℂ, ∀ k ∈ s, u k = lam * v k`.
  3. `triangle_inequality_c`: `‖z + w‖ ≤ ‖z‖ + ‖w‖` for all `z w : ℂ`.
  4. `reverse_triangle_inequality_c`: `|‖z‖ - ‖w‖| ≤ ‖z - w‖` for all `z w : ℂ`.
  Additional Lean-only technical typeclasses: None (uses standard `Finset ι` and `ℂ` from Mathlib).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5

open scoped BigOperators

-- Zone 3: Private Helper Lemmas
private lemma complex_mul_conj_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = (‖z‖ ^ 2 : ℝ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_norm_sq_sub_mul_expand (u v lam : ℂ) :
    (‖u - lam * v‖ ^ 2 : ℂ) =
      (‖u‖ ^ 2 : ℂ) - starRingEnd ℂ lam * (u * starRingEnd ℂ v) -
        lam * (starRingEnd ℂ u * v) + (‖lam‖ ^ 2 : ℂ) * (‖v‖ ^ 2 : ℂ) := by
  have h1 : (‖u - lam * v‖ ^ 2 : ℂ) = (u - lam * v) * starRingEnd ℂ (u - lam * v) := by
    exact_mod_cast (complex_mul_conj_eq_norm_sq (u - lam * v)).symm
  have h2 : (‖u‖ ^ 2 : ℂ) = u * starRingEnd ℂ u := by
    exact_mod_cast (complex_mul_conj_eq_norm_sq u).symm
  have h3 : (‖v‖ ^ 2 : ℂ) = v * starRingEnd ℂ v := by
    exact_mod_cast (complex_mul_conj_eq_norm_sq v).symm
  have h4 : (‖lam‖ ^ 2 : ℂ) = lam * starRingEnd ℂ lam := by
    exact_mod_cast (complex_mul_conj_eq_norm_sq lam).symm
  rw [h1, h2, h3, h4]
  simp only [map_sub, map_mul]
  ring

private lemma sum_norm_sq_sub_mul_eq
    {ι : Type*} (s : Finset ι) (u v : ι → ℂ) (lam : ℂ) :
    ((∑ k ∈ s, ‖u k - lam * v k‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k ∈ s, ‖u k‖ ^ 2 : ℝ) : ℂ) -
        starRingEnd ℂ lam * (∑ k ∈ s, u k * starRingEnd ℂ (v k)) -
        lam * starRingEnd ℂ (∑ k ∈ s, u k * starRingEnd ℂ (v k)) +
        ((‖lam‖ ^ 2 : ℝ) : ℂ) * ((∑ k ∈ s, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  have hsum :
      ∑ k ∈ s, (‖u k - lam * v k‖ : ℂ) ^ 2 =
        ∑ k ∈ s,
          ((‖u k‖ ^ 2 : ℂ) - starRingEnd ℂ lam * (u k * starRingEnd ℂ (v k)) -
            lam * (starRingEnd ℂ (u k) * v k) + (‖lam‖ ^ 2 : ℂ) * (‖v k‖ ^ 2 : ℂ)) :=
    Finset.sum_congr rfl fun k _ => complex_norm_sq_sub_mul_expand (u k) (v k) lam
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, map_sum,
    map_mul, Complex.conj_conj]

private lemma sum_norm_sq_eval_opt
    {ι : Type*} (s : Finset ι) (u v : ι → ℂ)
    (hB_pos : 0 < ∑ k ∈ s, ‖v k‖ ^ 2) :
    let A : ℝ := ∑ k ∈ s, ‖u k‖ ^ 2
    let B : ℝ := ∑ k ∈ s, ‖v k‖ ^ 2
    let C : ℂ := ∑ k ∈ s, u k * starRingEnd ℂ (v k)
    ∑ k ∈ s, ‖u k - (C / (B : ℂ)) * v k‖ ^ 2 = A - ‖C‖ ^ 2 / B := by
  intro A B C
  have hB_ne : (B : ℂ) ≠ 0 := by exact_mod_cast hB_pos.ne'
  have hC : ((∑ k ∈ s, ‖u k - (C / (B : ℂ)) * v k‖ ^ 2 : ℝ) : ℂ) =
      ((A - ‖C‖ ^ 2 / B : ℝ) : ℂ) := by
    rw [sum_norm_sq_sub_mul_eq s u v (C / (B : ℂ))]
    change (A : ℂ) - starRingEnd ℂ (C / (B : ℂ)) * C - (C / (B : ℂ)) * starRingEnd ℂ C +
        ((‖C / (B : ℂ)‖ ^ 2 : ℝ) : ℂ) * (B : ℂ) = ((A - ‖C‖ ^ 2 / B : ℝ) : ℂ)
    push_cast
    have hnorm : ‖C / (B : ℂ)‖ ^ 2 = ‖C‖ ^ 2 / B ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB_pos.le, div_pow]
    have hnorm_c : ((‖C / (B : ℂ)‖ : ℂ) ^ 2) = ((‖C‖ : ℂ) ^ 2) / ((B : ℂ) ^ 2) := by
      exact_mod_cast hnorm
    rw [hnorm_c]
    simp only [map_div₀, Complex.conj_ofReal]
    have hCC : starRingEnd ℂ C * C = ((‖C‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]
      exact_mod_cast complex_mul_conj_eq_norm_sq C
    have hCC' : C * starRingEnd ℂ C = ((‖C‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast complex_mul_conj_eq_norm_sq C
    field_simp [hB_ne]
    rw [hCC]
    push_cast
    ring
  exact_mod_cast hC

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
**Cauchy-Schwarz inequality in $\mathbb{C}^n$** (Proposition 1).
For any finite index set `s : Finset ι` and tuples `u v : ι → ℂ`,
`‖∑ k ∈ s, u k * starRingEnd ℂ (v k)‖ ^ 2 ≤ (∑ k ∈ s, ‖u k‖ ^ 2) * (∑ k ∈ s, ‖v k‖ ^ 2)`.
-/
theorem cauchy_schwarz_c
    {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖∑ k ∈ s, u k * starRingEnd ℂ (v k)‖ ^ 2 ≤
      (∑ k ∈ s, ‖u k‖ ^ 2) * (∑ k ∈ s, ‖v k‖ ^ 2) := by
  by_cases hv : ∀ k ∈ s, v k = 0
  · have hC : ∑ k ∈ s, u k * starRingEnd ℂ (v k) = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [hv k hk]
    have hB : ∑ k ∈ s, ‖v k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [hv k hk]
    simp [hC, hB]
  · push Not at hv
    obtain ⟨k₀, hk₀, hvk₀⟩ := hv
    have hB_pos : 0 < ∑ k ∈ s, ‖v k‖ ^ 2 :=
      Finset.sum_pos' (fun k _ => sq_nonneg ‖v k‖) ⟨k₀, hk₀, sq_pos_of_pos (norm_pos_iff.mpr hvk₀)⟩
    have h_opt := sum_norm_sq_eval_opt s u v hB_pos
    have h_nonneg : 0 ≤ ∑ k ∈ s, ‖u k - ((∑ k ∈ s, u k * starRingEnd ℂ (v k)) /
        ((∑ k ∈ s, ‖v k‖ ^ 2 : ℝ) : ℂ)) * v k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    rw [h_opt] at h_nonneg
    have h_div : ‖∑ k ∈ s, u k * starRingEnd ℂ (v k)‖ ^ 2 / (∑ k ∈ s, ‖v k‖ ^ 2) ≤
        ∑ k ∈ s, ‖u k‖ ^ 2 := by linarith
    exact (div_le_iff₀ hB_pos).mp h_div

/--
**Equality condition for Cauchy-Schwarz in $\mathbb{C}^n$** (Proposition 1).
When at least one `v k ≠ 0` for `k ∈ s`, equality holds iff `u` is a scalar multiple of `v` on `s`.
-/
theorem cauchy_schwarz_c_eq_iff
    {ι : Type*} (s : Finset ι) (u v : ι → ℂ) (hv : ∃ k ∈ s, v k ≠ 0) :
    ‖∑ k ∈ s, u k * starRingEnd ℂ (v k)‖ ^ 2 =
        (∑ k ∈ s, ‖u k‖ ^ 2) * (∑ k ∈ s, ‖v k‖ ^ 2) ↔
      ∃ lam : ℂ, ∀ k ∈ s, u k = lam * v k := by
  obtain ⟨k₀, hk₀, hvk₀⟩ := hv
  have hB_pos : 0 < ∑ k ∈ s, ‖v k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ => sq_nonneg ‖v k‖) ⟨k₀, hk₀, sq_pos_of_pos (norm_pos_iff.mpr hvk₀)⟩
  set B : ℝ := ∑ k ∈ s, ‖v k‖ ^ 2
  set C : ℂ := ∑ k ∈ s, u k * starRingEnd ℂ (v k)
  constructor
  · intro heq
    refine ⟨C / (B : ℂ), ?_⟩
    have h_opt := sum_norm_sq_eval_opt s u v hB_pos
    have h_zero : ∑ k ∈ s, ‖u k - (C / (B : ℂ)) * v k‖ ^ 2 = 0 := by
      rw [h_opt]
      have hdiv : ‖C‖ ^ 2 / B = ∑ k ∈ s, ‖u k‖ ^ 2 := by
        rw [div_eq_iff hB_pos.ne']
        exact heq
      linarith
    have h_terms := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp h_zero
    intro k hk
    have hk_zero : ‖u k - (C / (B : ℂ)) * v k‖ ^ 2 = 0 := h_terms k hk
    have h_norm_zero : ‖u k - (C / (B : ℂ)) * v k‖ = 0 := sq_eq_zero_iff.mp hk_zero
    exact sub_eq_zero.mp (norm_eq_zero.mp h_norm_zero)
  · rintro ⟨lam, hlam⟩
    have hC : C = lam * (B : ℂ) := by
      change ∑ k ∈ s, u k * starRingEnd ℂ (v k) = lam * ((∑ k ∈ s, ‖v k‖ ^ 2 : ℝ) : ℂ)
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hlam k hk, mul_assoc]
      have hv_sq : v k * starRingEnd ℂ (v k) = (‖v k‖ ^ 2 : ℂ) := by
        exact_mod_cast complex_mul_conj_eq_norm_sq (v k)
      rw [hv_sq]
    have hA : ∑ k ∈ s, ‖u k‖ ^ 2 = ‖lam‖ ^ 2 * B := by
      rw [show B = ∑ k ∈ s, ‖v k‖ ^ 2 from rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hlam k hk, norm_mul, mul_pow]
    rw [hC, hA, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB_pos.le, mul_pow]
    ring

/--
**Direct triangle inequality in $\mathbb{C}$** (Proposition 2).
For all `z w : ℂ`, `‖z + w‖ ≤ ‖z‖ + ‖w‖`.
-/
theorem triangle_inequality_c (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := by
  have hsq : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by
    have h1 : (‖z + w‖ ^ 2 : ℂ) =
        (‖z‖ ^ 2 : ℂ) + (z * starRingEnd ℂ w + starRingEnd ℂ (z * starRingEnd ℂ w)) +
          (‖w‖ ^ 2 : ℂ) := by
      have hzw : (‖z + w‖ ^ 2 : ℂ) = (z + w) * starRingEnd ℂ (z + w) := by
        exact_mod_cast (complex_mul_conj_eq_norm_sq (z + w)).symm
      have hz : (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
        exact_mod_cast (complex_mul_conj_eq_norm_sq z).symm
      have hw : (‖w‖ ^ 2 : ℂ) = w * starRingEnd ℂ w := by
        exact_mod_cast (complex_mul_conj_eq_norm_sq w).symm
      rw [hzw, hz, hw]
      simp only [map_add, map_mul, Complex.conj_conj]
      ring
    have h2 : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * starRingEnd ℂ w).re + ‖w‖ ^ 2 := by
      have hre : z * starRingEnd ℂ w + starRingEnd ℂ (z * starRingEnd ℂ w) =
          (2 * (z * starRingEnd ℂ w).re : ℝ) := by
        rw [Complex.add_conj]
      rw [hre] at h1
      exact_mod_cast h1
    have hre_le : (z * starRingEnd ℂ w).re ≤ ‖z‖ * ‖w‖ := by
      calc (z * starRingEnd ℂ w).re
          ≤ ‖z * starRingEnd ℂ w‖ := Complex.re_le_norm _
        _ = ‖z‖ * ‖starRingEnd ℂ w‖ := norm_mul _ _
        _ = ‖z‖ * ‖w‖ := by rw [Complex.norm_conj]
    linarith [h2, hre_le]
  nlinarith [norm_nonneg (z + w), norm_nonneg z, norm_nonneg w]

/--
**Reverse triangle inequality in $\mathbb{C}$** (Proposition 2).
For all `z w : ℂ`, `|‖z‖ - ‖w‖| ≤ ‖z - w‖`.
-/
theorem reverse_triangle_inequality_c (z w : ℂ) : |‖z‖ - ‖w‖| ≤ ‖z - w‖ := by
  have h1 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := by
    have := triangle_inequality_c (z - w) w
    simp only [sub_add_cancel] at this
    linarith
  have h2 : -(‖z‖ - ‖w‖) ≤ ‖z - w‖ := by
    have := triangle_inequality_c (w - z) z
    simp only [sub_add_cancel, norm_sub_rev] at this
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

-- Zone 6: Non-Vacuity Witness
lemma cauchy_schwarz_triangle_c_nonvacuity :
    ∃ (u v : Fin 2 → ℂ),
      (∃ k ∈ (Finset.univ : Finset (Fin 2)), v k ≠ 0) ∧
      ‖∑ k ∈ Finset.univ, u k * starRingEnd ℂ (v k)‖ ^ 2 ≤
        (∑ k ∈ Finset.univ, ‖u k‖ ^ 2) * (∑ k ∈ Finset.univ, ‖v k‖ ^ 2) ∧
      ‖u 0 + v 0‖ ≤ ‖u 0‖ + ‖v 0‖ ∧
      |‖u 0‖ - ‖v 0‖| ≤ ‖u 0 - v 0‖ := by
  refine ⟨![1, Complex.I], ![1, 0], ⟨0, Finset.mem_univ _, by norm_num⟩, ?_, ?_, ?_⟩
  · exact cauchy_schwarz_c Finset.univ _ _
  · exact triangle_inequality_c _ _
  · exact reverse_triangle_inequality_c _ _

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.cauchy_schwarz_c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_c

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.cauchy_schwarz_c_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_c_eq_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.triangle_inequality_c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triangle_inequality_c

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.reverse_triangle_inequality_c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reverse_triangle_inequality_c

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.cauchy_schwarz_triangle_c_nonvacuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_triangle_c_nonvacuity

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5
