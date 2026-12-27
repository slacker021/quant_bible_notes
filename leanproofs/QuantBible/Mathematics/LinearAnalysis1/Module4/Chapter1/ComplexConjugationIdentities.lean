import Mathlib.Analysis.Complex.Norm

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Proposition: Algebraic and Modulus Identities for Complex Conjugation
# Markdown Proof: [[Proof of Algebraic and Modulus Identities for Complex Conjugation]]
# Primary Source: Standard complex field algebra and Euclidean modulus properties in `ℂ`
# Signature Fidelity Note: Every identity mirrors items 1-9 of the Markdown proof 1-to-1 using
  canonical Mathlib types `ℂ`, `starRingEnd ℂ`, `Complex.re`, `Complex.im`, and the Euclidean
  norm `‖·‖`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Complex

-- Zone 5: Primary Target Theorems (Items 1-5)

/--
Item 1: Establishes that the sum of a complex number and its conjugate equals
twice its real part.
-/
theorem add_conj_eq_two_re (z : ℂ) :
    z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
  have h_re : (z + starRingEnd ℂ z).re = (2 * (z.re : ℂ)).re := by
    simp
    ring
  have h_im : (z + starRingEnd ℂ z).im = (2 * (z.re : ℂ)).im := by
    simp
  exact Complex.ext h_re h_im

/--
Item 2: Establishes that the difference of a complex number and its conjugate equals
twice `i` times its imaginary part.
-/
theorem sub_conj_eq_two_im (z : ℂ) :
    z - starRingEnd ℂ z = 2 * I * (z.im : ℂ) := by
  have h_re : (z - starRingEnd ℂ z).re = (2 * I * (z.im : ℂ)).re := by
    simp
  have h_im : (z - starRingEnd ℂ z).im = (2 * I * (z.im : ℂ)).im := by
    simp
    ring
  exact Complex.ext h_re h_im

/--
Item 3: Establishes the modulus-square identity `z * conj z = |z| ^ 2`.
-/
theorem mul_conj_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
  have h_norm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h_re : (z * starRingEnd ℂ z).re = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.mul_re]
    ring
  have h_im : (z * starRingEnd ℂ z).im = 0 := by
    simp [Complex.mul_im]
    ring
  calc
    z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [sq]
      · simp [sq]; ring
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [h_norm_sq]
    _ = (‖z‖ : ℂ) ^ 2 := by
      push_cast
      rfl

/--
Item 4a: Establishes additivity of complex conjugation.
-/
theorem conj_add (w z : ℂ) :
    starRingEnd ℂ (w + z) = starRingEnd ℂ w + starRingEnd ℂ z := by
  exact map_add (starRingEnd ℂ) w z

/--
Item 4b: Establishes multiplicativity of complex conjugation.
-/
theorem conj_mul (w z : ℂ) :
    starRingEnd ℂ (w * z) = starRingEnd ℂ w * starRingEnd ℂ z := by
  exact map_mul (starRingEnd ℂ) w z

/--
Item 5a: Establishes that complex conjugation is an involution.
-/
theorem conj_conj (z : ℂ) :
    starRingEnd ℂ (starRingEnd ℂ z) = z := by
  exact Complex.conj_conj z

/--
Item 5b: Establishes that a complex number is fixed by conjugation if and only if
its imaginary part is zero.
-/
theorem conj_eq_self_iff_im_eq_zero (z : ℂ) :
    starRingEnd ℂ z = z ↔ z.im = 0 := by
  constructor
  · intro h_fix
    have h_diff : z - starRingEnd ℂ z = 0 := sub_eq_zero.mpr h_fix.symm
    have h_two_im : 2 * I * (z.im : ℂ) = 0 := by
      calc
        2 * I * (z.im : ℂ) = z - starRingEnd ℂ z := (sub_conj_eq_two_im z).symm
        _ = 0 := h_diff
    have h_two_I_ne : (2 * I : ℂ) ≠ 0 := by
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero
    have h_im_c : (z.im : ℂ) = 0 := (mul_eq_zero.mp h_two_im).resolve_left h_two_I_ne
    exact_mod_cast h_im_c
  · intro h_im
    exact Complex.ext (by simp) (by simp [h_im])

/--
Item 5c: Establishes that a complex number is fixed by conjugation if and only if
it lies in the real subfield `ℝ ⊆ ℂ`.
-/
theorem conj_eq_self_iff_mem_real (z : ℂ) :
    starRingEnd ℂ z = z ↔ ∃ x : ℝ, (x : ℂ) = z := by
  constructor
  · intro h_fix
    have h_im : z.im = 0 := (conj_eq_self_iff_im_eq_zero z).mp h_fix
    exact ⟨z.re, Complex.ext (by simp) (by simp [h_im])⟩
  · rintro ⟨x, rfl⟩
    exact (conj_eq_self_iff_im_eq_zero (x : ℂ)).mpr (by simp)

-- Zone 5 (continued): Items 6-9: Modulus Bounds, Multiplicativity, and Triangle Inequalities

/--
Item 6a: Establishes that the absolute value of the real part is bounded above by the modulus.
-/
theorem abs_re_le_norm (z : ℂ) :
    |z.re| ≤ ‖z‖ := by
  have h_sq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  have h_sqrt : Real.sqrt (z.re ^ 2) ≤ Real.sqrt (‖z‖ ^ 2) := Real.sqrt_le_sqrt h_sq
  calc
    |z.re| = Real.sqrt (z.re ^ 2) := (Real.sqrt_sq_eq_abs z.re).symm
    _ ≤ Real.sqrt (‖z‖ ^ 2) := h_sqrt
    _ = ‖z‖ := Real.sqrt_sq (norm_nonneg z)

/--
Item 6b: Establishes that the absolute value of the imaginary part is bounded above by the modulus.
-/
theorem abs_im_le_norm (z : ℂ) :
    |z.im| ≤ ‖z‖ := by
  have h_sq : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.re]
  have h_sqrt : Real.sqrt (z.im ^ 2) ≤ Real.sqrt (‖z‖ ^ 2) := Real.sqrt_le_sqrt h_sq
  calc
    |z.im| = Real.sqrt (z.im ^ 2) := (Real.sqrt_sq_eq_abs z.im).symm
    _ ≤ Real.sqrt (‖z‖ ^ 2) := h_sqrt
    _ = ‖z‖ := Real.sqrt_sq (norm_nonneg z)

/--
Item 7: Establishes invariance of the modulus under complex conjugation.
-/
theorem norm_conj (z : ℂ) :
    ‖starRingEnd ℂ z‖ = ‖z‖ := by
  have h_sq : ‖starRingEnd ℂ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
  have h_sqrt : Real.sqrt (‖starRingEnd ℂ z‖ ^ 2) = Real.sqrt (‖z‖ ^ 2) :=
    congrArg Real.sqrt h_sq
  calc
    ‖starRingEnd ℂ z‖ = Real.sqrt (‖starRingEnd ℂ z‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖z‖ ^ 2) := h_sqrt
    _ = ‖z‖ := Real.sqrt_sq (norm_nonneg z)

/--
Item 8: Establishes multiplicativity of the complex modulus.
-/
theorem norm_mul (w z : ℂ) :
    ‖w * z‖ = ‖w‖ * ‖z‖ := by
  have h_sq_c : (‖w * z‖ : ℂ) ^ 2 = ((‖w‖ * ‖z‖ : ℝ) : ℂ) ^ 2 := by
    calc
      (‖w * z‖ : ℂ) ^ 2 = (w * z) * starRingEnd ℂ (w * z) := (mul_conj_eq_norm_sq (w * z)).symm
      _ = (w * z) * (starRingEnd ℂ w * starRingEnd ℂ z) := by rw [conj_mul]
      _ = (w * starRingEnd ℂ w) * (z * starRingEnd ℂ z) := by ring
      _ = (‖w‖ : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 := by rw [mul_conj_eq_norm_sq, mul_conj_eq_norm_sq]
      _ = ((‖w‖ * ‖z‖ : ℝ) : ℂ) ^ 2 := by
        push_cast
        ring
  have h_sq : ‖w * z‖ ^ 2 = (‖w‖ * ‖z‖) ^ 2 := by
    exact_mod_cast h_sq_c
  have h_nonneg_rhs : 0 ≤ ‖w‖ * ‖z‖ := mul_nonneg (norm_nonneg w) (norm_nonneg z)
  calc
    ‖w * z‖ = Real.sqrt (‖w * z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((‖w‖ * ‖z‖) ^ 2) := congrArg Real.sqrt h_sq
    _ = ‖w‖ * ‖z‖ := Real.sqrt_sq h_nonneg_rhs

/--
Item 9a: Establishes the triangle inequality in `ℂ`.
-/
theorem norm_add_le (w z : ℂ) :
    ‖w + z‖ ≤ ‖w‖ + ‖z‖ := by
  have h_conj_cross : z * starRingEnd ℂ w = starRingEnd ℂ (w * starRingEnd ℂ z) := by
    calc
      z * starRingEnd ℂ w = starRingEnd ℂ w * z := by ring
      _ = starRingEnd ℂ w * starRingEnd ℂ (starRingEnd ℂ z) := by rw [conj_conj]
      _ = starRingEnd ℂ (w * starRingEnd ℂ z) := (conj_mul w (starRingEnd ℂ z)).symm
  have h_eq_c :
      (‖w + z‖ : ℂ) ^ 2 =
        (‖w‖ : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2 + 2 * ((w * starRingEnd ℂ z).re : ℂ) := by
    calc
      (‖w + z‖ : ℂ) ^ 2 = (w + z) * starRingEnd ℂ (w + z) := (mul_conj_eq_norm_sq (w + z)).symm
      _ = (w + z) * (starRingEnd ℂ w + starRingEnd ℂ z) := by rw [conj_add]
      _ = w * starRingEnd ℂ w + z * starRingEnd ℂ z +
            (w * starRingEnd ℂ z + z * starRingEnd ℂ w) := by ring
      _ = (‖w‖ : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2 +
            (w * starRingEnd ℂ z + starRingEnd ℂ (w * starRingEnd ℂ z)) := by
        rw [mul_conj_eq_norm_sq, mul_conj_eq_norm_sq, h_conj_cross]
      _ = (‖w‖ : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2 + 2 * ((w * starRingEnd ℂ z).re : ℂ) := by
        rw [add_conj_eq_two_re]
  have h_eq : ‖w + z‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 + 2 * (w * starRingEnd ℂ z).re := by
    exact_mod_cast h_eq_c
  have h_re_bound : (w * starRingEnd ℂ z).re ≤ ‖w‖ * ‖z‖ := by
    calc
      (w * starRingEnd ℂ z).re ≤ |(w * starRingEnd ℂ z).re| := le_abs_self _
      _ ≤ ‖w * starRingEnd ℂ z‖ := abs_re_le_norm _
      _ = ‖w‖ * ‖starRingEnd ℂ z‖ := norm_mul w (starRingEnd ℂ z)
      _ = ‖w‖ * ‖z‖ := by rw [norm_conj]
  have h_sq_le : ‖w + z‖ ^ 2 ≤ (‖w‖ + ‖z‖) ^ 2 := by
    nlinarith [h_eq, h_re_bound]
  have h_nonneg_rhs : 0 ≤ ‖w‖ + ‖z‖ := add_nonneg (norm_nonneg w) (norm_nonneg z)
  calc
    ‖w + z‖ = Real.sqrt (‖w + z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((‖w‖ + ‖z‖) ^ 2) := Real.sqrt_le_sqrt h_sq_le
    _ = ‖w‖ + ‖z‖ := Real.sqrt_sq h_nonneg_rhs

/--
Item 9b: Establishes the reverse triangle inequality in `ℂ`.
-/
theorem abs_norm_sub_norm_le (w z : ℂ) :
    |‖w‖ - ‖z‖| ≤ ‖w - z‖ := by
  have h_fwd : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := by
    have h_tri : ‖(w - z) + z‖ ≤ ‖w - z‖ + ‖z‖ := norm_add_le (w - z) z
    have h_simp : (w - z) + z = w := by ring
    rw [h_simp] at h_tri
    linarith
  have h_bwd : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by
    have h_tri : ‖(z - w) + w‖ ≤ ‖z - w‖ + ‖w‖ := norm_add_le (z - w) w
    have h_simp : (z - w) + w = z := by ring
    rw [h_simp] at h_tri
    have h_neg : ‖z - w‖ = ‖w - z‖ := by
      calc
        ‖z - w‖ = ‖(-1 : ℂ) * (w - z)‖ := by ring_nf
        _ = ‖(-1 : ℂ)‖ * ‖w - z‖ := norm_mul (-1) (w - z)
        _ = 1 * ‖w - z‖ := by
          have h_one : ‖(-1 : ℂ)‖ = 1 := by
            have h_sq : ‖(-1 : ℂ)‖ ^ 2 = 1 := by
              rw [Complex.sq_norm, Complex.normSq_apply]
              norm_num
            nlinarith [norm_nonneg (-1 : ℂ)]
          rw [h_one]
        _ = ‖w - z‖ := by ring
    linarith
  exact abs_le.mpr ⟨by linarith, h_fwd⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Exhibits the explicit non-degenerate pair `w = 1 + i` and `z = 3 - 4i` from the
Markdown proof, verifying non-zero imaginary parts and the modulus values.
-/
lemma complex_conjugation_identities_witness :
    ∃ (w z : ℂ),
      w = 1 + I ∧
      z = 3 - 4 * I ∧
      w.im ≠ 0 ∧
      z.im ≠ 0 ∧
      starRingEnd ℂ z = 3 + 4 * I ∧
      ‖z‖ = 5 ∧
      ‖w + z‖ = 5 ∧
      ‖w + z‖ ≤ ‖w‖ + ‖z‖ := by
  refine ⟨1 + I, 3 - 4 * I, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact Complex.ext (by simp) (by simp)
  · have h_sq : ‖(3 - 4 * I : ℂ)‖ ^ 2 = 25 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (3 - 4 * I : ℂ)]
  · have h_sq : ‖(1 + I : ℂ) + (3 - 4 * I)‖ ^ 2 = 25 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg ((1 + I : ℂ) + (3 - 4 * I))]
  · exact norm_add_le (1 + I) (3 - 4 * I)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.add_conj_eq_two_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms add_conj_eq_two_re

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.sub_conj_eq_two_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_conj_eq_two_im

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.mul_conj_eq_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_conj_eq_norm_sq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.conj_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.conj_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_mul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.conj_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_conj

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.conj_eq_self_iff_im_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_eq_self_iff_im_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.conj_eq_self_iff_mem_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_eq_self_iff_mem_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.abs_re_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_re_le_norm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.abs_im_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_im_le_norm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.norm_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_conj

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.norm_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.norm_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_add_le

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.abs_norm_sub_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_norm_sub_norm_le

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.complex_conjugation_identities_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_conjugation_identities_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
