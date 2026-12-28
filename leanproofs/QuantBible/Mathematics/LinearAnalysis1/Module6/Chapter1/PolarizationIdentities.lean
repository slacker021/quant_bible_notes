-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces (Chapter 1)
# Target: Real and Complex Polarization Identities
# Markdown Proof: [[Proof of the Polarization Identities]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 6
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace ℝ V]`,
  and `[InnerProductSpace ℂ V]`. Because Mathlib's `InnerProductSpace ℂ V` is conjugate-linear
  in the first argument and linear in the second argument, the complex polarization identity is
  stated for `inner ℂ v u` (which is linear in `u` and conjugate-linear in `v`), matching the
  first-slot linearity convention of the Markdown proof.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1

-- Zone 5: Primary Target Theorems

section RealPolarization

/--
Establishes the real polarization identity for an arbitrary real inner product space `V`
and arbitrary vectors `u, v ∈ V`.
-/
theorem real_polarization_identity
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) :
    inner ℝ u v = (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) := by
  -- Milestone 1: Expand `‖u + v‖ ^ 2` and `‖u - v‖ ^ 2` using real inner product symmetry.
  have h_add : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    exact norm_add_sq_real u v
  have h_sub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    exact norm_sub_sq_real u v
  -- Milestone 2: Subtract the two expansions and divide by 4.
  have h_diff : ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * inner ℝ u v := by
    linarith [h_add, h_sub]
  linarith [h_diff]

/--
Certifies non-vacuity and non-degeneracy of `real_polarization_identity` using the explicit
witness `u = (2, 1)` and `v = (1, 0)` in `ℝ²`.
-/
lemma real_polarization_identity_witness :
    ∃ (u v : EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧
      inner ℝ u v = 2 ∧
      (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) = inner ℝ u v := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [u] at this
  · intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [v] at this
  · simp [u, v, EuclideanSpace.inner_eq_star_dotProduct]
  · exact (real_polarization_identity u v).symm

end RealPolarization

section ComplexPolarization

/--
Establishes the complex polarization identity for an arbitrary complex inner product space `V`
and arbitrary vectors `u, v ∈ V`, using `⟪v, u⟫_ℂ` so that the inner product is linear in `u`
and conjugate-linear in `v` (matching the Markdown proof convention).
-/
theorem complex_polarization_identity
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : V) :
    inner ℂ v u =
      (1 / 4 : ℂ) *
        ((‖u + v‖ : ℂ) ^ 2 - (‖u - v‖ : ℂ) ^ 2 +
          Complex.I * (‖u + Complex.I • v‖ : ℂ) ^ 2 -
          Complex.I * (‖u - Complex.I • v‖ : ℂ) ^ 2) := by
  -- Milestone 1: Express squared norms via the inner product.
  have h_norm_sq : ∀ x : V, (‖x‖ : ℂ) ^ 2 = inner ℂ x x := by
    intro x
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  -- Milestone 2: Expand `‖u + v‖ ^ 2 - ‖u - v‖ ^ 2`.
  have h_real_part :
      (‖u + v‖ : ℂ) ^ 2 - (‖u - v‖ : ℂ) ^ 2 = 2 * (inner ℂ v u + inner ℂ u v) := by
    rw [h_norm_sq (u + v), h_norm_sq (u - v)]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  -- Milestone 3: Replace `v` with `I • v` and expand `‖u + I • v‖ ^ 2 - ‖u - I • v‖ ^ 2`.
  have h_imag_raw :
      (‖u + Complex.I • v‖ : ℂ) ^ 2 - (‖u - Complex.I • v‖ : ℂ) ^ 2 =
        2 * (-Complex.I * inner ℂ v u + Complex.I * inner ℂ u v) := by
    rw [h_norm_sq (u + Complex.I • v), h_norm_sq (u - Complex.I • v)]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    ring
  -- Milestone 4: Multiply the second identity by `I` and use `I ^ 2 = -1`.
  have h_imag_part :
      Complex.I * (‖u + Complex.I • v‖ : ℂ) ^ 2 -
        Complex.I * (‖u - Complex.I • v‖ : ℂ) ^ 2 =
        2 * (inner ℂ v u - inner ℂ u v) := by
    calc
      Complex.I * (‖u + Complex.I • v‖ : ℂ) ^ 2 -
          Complex.I * (‖u - Complex.I • v‖ : ℂ) ^ 2
        = Complex.I * ((‖u + Complex.I • v‖ : ℂ) ^ 2 - (‖u - Complex.I • v‖ : ℂ) ^ 2) := by
            ring
      _ = Complex.I * (2 * (-Complex.I * inner ℂ v u + Complex.I * inner ℂ u v)) := by
            rw [h_imag_raw]
      _ = 2 * (inner ℂ v u - inner ℂ u v) := by
            have hI : Complex.I ^ 2 = -1 := Complex.I_sq
            ring_nf
            rw [hI]
            ring
  -- Milestone 5: Combine both parts to cancel `inner ℂ u v` and divide by 4.
  have h_sum :
      (‖u + v‖ : ℂ) ^ 2 - (‖u - v‖ : ℂ) ^ 2 +
        Complex.I * (‖u + Complex.I • v‖ : ℂ) ^ 2 -
        Complex.I * (‖u - Complex.I • v‖ : ℂ) ^ 2 = 4 * inner ℂ v u := by
    calc
      (‖u + v‖ : ℂ) ^ 2 - (‖u - v‖ : ℂ) ^ 2 +
          Complex.I * (‖u + Complex.I • v‖ : ℂ) ^ 2 -
          Complex.I * (‖u - Complex.I • v‖ : ℂ) ^ 2
        = ((‖u + v‖ : ℂ) ^ 2 - (‖u - v‖ : ℂ) ^ 2) +
            (Complex.I * (‖u + Complex.I • v‖ : ℂ) ^ 2 -
              Complex.I * (‖u - Complex.I • v‖ : ℂ) ^ 2) := by
            ring
      _ = 2 * (inner ℂ v u + inner ℂ u v) + 2 * (inner ℂ v u - inner ℂ u v) := by
            rw [h_real_part, h_imag_part]
      _ = 4 * inner ℂ v u := by ring
  rw [h_sum]
  ring

/--
Certifies non-vacuity and non-degeneracy of `complex_polarization_identity` using the explicit
witness `u = (1, 1)` and `v = (i, 1)` in `ℂ²`.
-/
lemma complex_polarization_identity_witness :
    ∃ (u v : EuclideanSpace ℂ (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧
      inner ℂ v u = 1 - Complex.I ∧
      (1 / 4 : ℂ) *
        ((‖u + v‖ : ℂ) ^ 2 - (‖u - v‖ : ℂ) ^ 2 +
          Complex.I * (‖u + Complex.I • v‖ : ℂ) ^ 2 -
          Complex.I * (‖u - Complex.I • v‖ : ℂ) ^ 2) = inner ℂ v u := by
  let u : EuclideanSpace ℂ (Fin 2) := !₂[1, 1]
  let v : EuclideanSpace ℂ (Fin 2) := !₂[Complex.I, 1]
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [u] at this
  · intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [v, Complex.I_ne_zero] at this
  · simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
    ring
  · exact (complex_polarization_identity u v).symm

end ComplexPolarization

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.real_polarization_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_polarization_identity

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.real_polarization_identity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_polarization_identity_witness

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.complex_polarization_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_polarization_identity

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.complex_polarization_identity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_polarization_identity_witness

end QuantBible.LinearAnalysis1.Module6.Chapter1
