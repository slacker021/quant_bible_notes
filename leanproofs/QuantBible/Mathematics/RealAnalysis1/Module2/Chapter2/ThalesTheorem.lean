-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Theorem: Thales' Intercept Theorem
# Markdown Proof: [[Proof of Thales' Theorem]]
# Primary Source: Euclid, *Elements*, Book VI, Proposition 2;
  V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Formalized in coordinate-free generality over any real
  normed vector space `V` (`[NormedAddCommGroup V] [NormedSpace ℝ V]`), which
  specializes directly to the Euclidean plane `ℝ²`.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes Thales' Intercept Theorem (vertex-to-intercept ratios): if two distinct
transversals through `A` with linearly independent direction vectors `u = B - A` and
`v = C - A` are intercepted at `D = A + t • u` and `E = A + s • v` by a line parallel
to `C - B` (`E - D = lam • (C - B)`), then `t = s = lam` and
`‖D - A‖ / ‖B - A‖ = ‖E - A‖ / ‖C - A‖`.
-/
theorem thales_theorem_ratio
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B C D E : V)
    (t s lam : ℝ)
    (h_indep : LinearIndependent ℝ ![B - A, C - A])
    (h_D : D = A + t • (B - A))
    (h_E : E = A + s • (C - A))
    (h_par : E - D = lam • (C - B)) :
    t = s ∧ s = lam ∧ ‖D - A‖ / ‖B - A‖ = ‖E - A‖ / ‖C - A‖ := by
  let u : V := B - A
  let v : V := C - A
  -- Milestone 1: Rewrite `E - D = lam • (C - B)` as `(lam - t) • u + (s - lam) • v = 0`.
  have h_ED : E - D = s • v - t • u := by
    rw [h_E, h_D]
    module
  have h_CB : C - B = v - u := by
    dsimp [u, v]
    module
  have h_lincomb : (lam - t) • u + (s - lam) • v = 0 := by
    have h_eq : s • v - t • u = lam • (v - u) := by
      rw [← h_ED, ← h_CB]
      exact h_par
    have h_sub : (s • v - t • u) - lam • (v - u) = 0 := sub_eq_zero.mpr h_eq
    have h_rearrange : (lam - t) • u + (s - lam) • v = (s • v - t • u) - lam • (v - u) := by
      module
    rw [h_rearrange, h_sub]
  -- Milestone 2: Extract `lam - t = 0` and `s - lam = 0` from linear independence of `![u, v]`.
  have h_coeffs : lam - t = 0 ∧ s - lam = 0 := by
    have h_sum : ∑ i : Fin 2, (![lam - t, s - lam] i) • (![u, v] i) = 0 := by
      simpa [Fin.sum_univ_two] using h_lincomb
    have h_zero := Fintype.linearIndependent_iff.mp h_indep ![lam - t, s - lam] h_sum
    exact ⟨h_zero 0, h_zero 1⟩
  have h_t_eq_lam : t = lam := by linarith [h_coeffs.1]
  have h_s_eq_lam : s = lam := by linarith [h_coeffs.2]
  have h_t_eq_s : t = s := by linarith
  -- Milestone 3: Evaluate the norm ratios `‖D - A‖ / ‖B - A‖` and `‖E - A‖ / ‖C - A‖`.
  have hu_ne : u ≠ 0 := h_indep.ne_zero 0
  have hv_ne : v ≠ 0 := h_indep.ne_zero 1
  have hu_norm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have h_DA : D - A = t • u := by
    rw [h_D]
    module
  have h_EA : E - A = s • v := by
    rw [h_E]
    module
  have h_ratio : ‖D - A‖ / ‖B - A‖ = ‖E - A‖ / ‖C - A‖ := by
    calc
      ‖D - A‖ / ‖B - A‖ = ‖t • u‖ / ‖u‖ := by rw [h_DA]
      _ = (|t| * ‖u‖) / ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |t| := mul_div_cancel_right₀ |t| hu_norm_ne
      _ = |s| := by rw [h_t_eq_s]
      _ = (|s| * ‖v‖) / ‖v‖ := (mul_div_cancel_right₀ |s| hv_norm_ne).symm
      _ = ‖s • v‖ / ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖E - A‖ / ‖C - A‖ := by rw [h_EA]
  exact ⟨h_t_eq_s, h_s_eq_lam, h_ratio⟩

/--
Establishes the segment-ratio form of Thales' Theorem for `t ≠ 1`:
`‖D - A‖ / ‖B - D‖ = ‖E - A‖ / ‖C - E‖`.
-/
theorem thales_theorem_segment_ratio
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B C D E : V)
    (t s lam : ℝ)
    (h_indep : LinearIndependent ℝ ![B - A, C - A])
    (h_D : D = A + t • (B - A))
    (h_E : E = A + s • (C - A))
    (h_par : E - D = lam • (C - B))
    (h_t_ne_one : t ≠ 1) :
    ‖D - A‖ / ‖B - D‖ = ‖E - A‖ / ‖C - E‖ := by
  obtain ⟨h_t_eq_s, _, _⟩ := thales_theorem_ratio A B C D E t s lam h_indep h_D h_E h_par
  let u : V := B - A
  let v : V := C - A
  have hu_norm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (h_indep.ne_zero 0)
  have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (h_indep.ne_zero 1)
  have h_one_sub_ne : |1 - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h_t_ne_one))
  have h_DA : D - A = t • u := by rw [h_D]; module
  have h_BD : B - D = (1 - t) • u := by rw [h_D]; dsimp [u]; module
  have h_EA : E - A = s • v := by rw [h_E]; module
  have h_CE : C - E = (1 - s) • v := by rw [h_E]; dsimp [v]; module
  calc
    ‖D - A‖ / ‖B - D‖ = (|t| * ‖u‖) / (|1 - t| * ‖u‖) := by
      rw [h_DA, h_BD, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = |t| / |1 - t| := mul_div_mul_right |t| |1 - t| hu_norm_ne
    _ = |s| / |1 - s| := by rw [h_t_eq_s]
    _ = (|s| * ‖v‖) / (|1 - s| * ‖v‖) := (mul_div_mul_right |s| |1 - s| hv_norm_ne).symm
    _ = ‖E - A‖ / ‖C - E‖ := by
      rw [h_EA, h_CE, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `thales_theorem_ratio` and `thales_theorem_segment_ratio`
are jointly satisfiable in `ℝ × ℝ` with a non-trivial scaling factor `t = 2`.
-/
lemma thales_theorem_witness :
    ∃ (A B C D E : ℝ × ℝ) (t s lam : ℝ),
      LinearIndependent ℝ ![B - A, C - A] ∧
      D = A + t • (B - A) ∧
      E = A + s • (C - A) ∧
      E - D = lam • (C - B) ∧
      t ≠ 1 ∧ t ≠ 0 := by
  refine ⟨(0, 0), (1, 0), (0, 1), (2, 0), (0, 2), 2, 2, 2, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg1 := congrArg Prod.fst hg
    have hg2 := congrArg Prod.snd hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul, sub_zero, mul_one, mul_zero, add_zero, zero_add] at hg1 hg2
    fin_cases i
    · exact hg1
    · exact hg2
  · ext <;> norm_num
  · ext <;> norm_num
  · ext <;> norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.thales_theorem_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thales_theorem_ratio

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.thales_theorem_segment_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thales_theorem_segment_ratio

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.thales_theorem_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thales_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
