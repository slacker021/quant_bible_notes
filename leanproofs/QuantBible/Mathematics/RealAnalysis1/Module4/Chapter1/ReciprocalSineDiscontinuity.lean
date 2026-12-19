-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 1
# Target: Proposition 1 & Proposition 2: Reciprocal Sine Discontinuity at Zero
# Markdown Proof:
  [[Proof that the Reciprocal Sine Function is Discontinuous When Its Input is Zero]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Section 9.3
# Signature Fidelity Note: Proposition 1 mirrors the ε-δ functional limit non-existence statement
  directly on `ℝ \ {0}`. Proposition 2 mirrors the non-continuity at `0` of every total extension
  `f_ext c : ℝ → ℝ` agreeing with `fun x ↦ Real.sin (1 / x)` on `ℝ \ {0}` and assigning `c` at `0`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Extends the reciprocal sine function `x ↦ Real.sin (1 / x)` from `ℝ \ {0}` to all of `ℝ`
by assigning the value `c` at `x = 0`.

**Reference:** Tao, *Analysis I*, 4th ed., 2022, Chapter 9, Example 9.3.16.
-/
noncomputable def reciprocal_sine_ext (c x : ℝ) : ℝ :=
  letI := Classical.propDecidable (x = 0)
  if x = 0 then c else Real.sin (1 / x)

/--
Verifies that `reciprocal_sine_ext` equals `c` at `0`.
-/
lemma reciprocal_sine_ext_zero (c : ℝ) :
    reciprocal_sine_ext c 0 = c := by
  classical
  simp [reciprocal_sine_ext]

/--
Verifies that `reciprocal_sine_ext` agrees with `Real.sin (1 / x)` for every nonzero `x : ℝ`.
-/
lemma reciprocal_sine_ext_of_ne_zero (c x : ℝ) (hx : x ≠ 0) :
    reciprocal_sine_ext c x = Real.sin (1 / x) := by
  classical
  simp [reciprocal_sine_ext, hx]

-- Zone 4: Private Algebraic Helper Lemmas
/--
First probe sequence `x_n = 1 / (π / 2 + 2π(n + 1))` converging to `0` from the right,
along which `Real.sin (1 / x_n) = 1`.
-/
private noncomputable def seq_one (n : ℕ) : ℝ :=
  1 / (Real.pi / 2 + 2 * Real.pi * ((n : ℝ) + 1))

/--
Second probe sequence `y_n = 1 / (π(n + 1))` converging to `0` from the right,
along which `Real.sin (1 / y_n) = 0`.
-/
private noncomputable def seq_zero (n : ℕ) : ℝ :=
  1 / (Real.pi * ((n : ℝ) + 1))

/--
Establishes strict positivity of the denominator of `seq_one n`.
-/
private lemma seq_one_denom_pos (n : ℕ) :
    0 < Real.pi / 2 + 2 * Real.pi * ((n : ℝ) + 1) := by
  have h_pi : 0 < Real.pi := Real.pi_pos
  have h_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  nlinarith

/--
Establishes strict positivity of the denominator of `seq_zero n`.
-/
private lemma seq_zero_denom_pos (n : ℕ) :
    0 < Real.pi * ((n : ℝ) + 1) := by
  have h_pi : 0 < Real.pi := Real.pi_pos
  have h_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact mul_pos h_pi h_n

/--
Establishes that `seq_one n` is strictly positive for every `n : ℕ`.
-/
private lemma seq_one_pos (n : ℕ) : 0 < seq_one n := by
  exact one_div_pos.mpr (seq_one_denom_pos n)

/--
Establishes that `seq_zero n` is strictly positive for every `n : ℕ`.
-/
private lemma seq_zero_pos (n : ℕ) : 0 < seq_zero n := by
  exact one_div_pos.mpr (seq_zero_denom_pos n)

/--
Evaluates `Real.sin (1 / seq_one n) = 1` for every `n : ℕ`.
-/
private lemma sin_inv_seq_one (n : ℕ) :
    Real.sin (1 / seq_one n) = 1 := by
  have h_denom_ne : Real.pi / 2 + 2 * Real.pi * ((n : ℝ) + 1) ≠ 0 :=
    ne_of_gt (seq_one_denom_pos n)
  have h_inv : 1 / seq_one n = Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold seq_one
    rw [one_div_one_div]
    push_cast
    ring
  rw [h_inv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

/--
Evaluates `Real.sin (1 / seq_zero n) = 0` for every `n : ℕ`.
-/
private lemma sin_inv_seq_zero (n : ℕ) :
    Real.sin (1 / seq_zero n) = 0 := by
  have h_denom_ne : Real.pi * ((n : ℝ) + 1) ≠ 0 :=
    ne_of_gt (seq_zero_denom_pos n)
  have h_inv : 1 / seq_zero n = ((n + 1 : ℕ) : ℝ) * Real.pi := by
    unfold seq_zero
    rw [one_div_one_div]
    push_cast
    ring
  rw [h_inv, Real.sin_nat_mul_pi]

/--
Given any `δ > 0`, produces an index `n : ℕ` for which both `|seq_one n| < δ`
and `|seq_zero n| < δ`.
-/
private lemma exists_seq_pair_lt (δ : ℝ) (h_δ_pos : 0 < δ) :
    ∃ n : ℕ, |seq_one n| < δ ∧ |seq_zero n| < δ := by
  have h_pi : 0 < Real.pi := Real.pi_pos
  obtain ⟨n, h_n⟩ := exists_nat_gt (1 / (Real.pi * δ))
  refine ⟨n, ?_, ?_⟩
  · -- Bound `|seq_one n| < δ`.
    have h_pos : 0 < seq_one n := seq_one_pos n
    rw [abs_of_pos h_pos]
    unfold seq_one
    have h_denom_pos : 0 < Real.pi / 2 + 2 * Real.pi * ((n : ℝ) + 1) := seq_one_denom_pos n
    rw [div_lt_iff₀ h_denom_pos]
    have h_pi_δ_pos : 0 < Real.pi * δ := mul_pos h_pi h_δ_pos
    have h_1 : 1 < (n : ℝ) * (Real.pi * δ) := (div_lt_iff₀ h_pi_δ_pos).mp h_n
    nlinarith
  · -- Bound `|seq_zero n| < δ`.
    have h_pos : 0 < seq_zero n := seq_zero_pos n
    rw [abs_of_pos h_pos]
    unfold seq_zero
    have h_denom_pos : 0 < Real.pi * ((n : ℝ) + 1) := seq_zero_denom_pos n
    rw [div_lt_iff₀ h_denom_pos]
    have h_pi_δ_pos : 0 < Real.pi * δ := mul_pos h_pi h_δ_pos
    have h_1 : 1 < (n : ℝ) * (Real.pi * δ) := (div_lt_iff₀ h_pi_δ_pos).mp h_n
    nlinarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
section Proposition1

/--
Establishes that the functional limit `lim_{x → 0} sin (1 / x)` does not exist in the
metric `ε`-`δ` sense.
-/
theorem reciprocal_sine_no_limit :
    ¬ (∃ L : ℝ, ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ x : ℝ, 0 < |x| → |x| < δ → |Real.sin (1 / x) - L| < ε) := by
  -- Milestone 1: Assume for contradiction that a limit `L : ℝ` exists.
  rintro ⟨L, h_lim⟩
  -- Milestone 2: Apply the limit definition with tolerance `ε = 1 / 2`.
  obtain ⟨δ, h_δ_pos, h_bound⟩ := h_lim (1 / 2) (by norm_num)
  -- Milestone 3: Select an index `n : ℕ` where both probe sequences lie inside `(0, δ)`.
  obtain ⟨n, h_x_lt, h_y_lt⟩ := exists_seq_pair_lt δ h_δ_pos
  have h_x_pos : 0 < |seq_one n| := abs_pos.mpr (ne_of_gt (seq_one_pos n))
  have h_y_pos : 0 < |seq_zero n| := abs_pos.mpr (ne_of_gt (seq_zero_pos n))
  -- Milestone 4: Evaluate the bound along `seq_one n` (value `1`) and `seq_zero n` (value `0`).
  have h_near_one : |1 - L| < 1 / 2 := by
    have h := h_bound (seq_one n) h_x_pos h_x_lt
    rwa [sin_inv_seq_one n] at h
  have h_near_zero : |0 - L| < 1 / 2 := by
    have h := h_bound (seq_zero n) h_y_pos h_y_lt
    rwa [sin_inv_seq_zero n] at h
  -- Milestone 5: Derive a contradiction from the disjoint intervals around `1` and `0`.
  rw [abs_lt] at h_near_one h_near_zero
  linarith

end Proposition1

section Proposition2

/--
Establishes that no value `c : ℝ` assigned at `0` makes the extended reciprocal sine
function `reciprocal_sine_ext c` continuous at `0` in the metric `ε`-`δ` sense.
-/
theorem reciprocal_sine_ext_not_continuous_at_zero (c : ℝ) :
    ¬ (∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ x : ℝ, |x - 0| < δ →
            |reciprocal_sine_ext c x - reciprocal_sine_ext c 0| < ε) := by
  -- Milestone 1: Assume for contradiction that `reciprocal_sine_ext c` is continuous at `0`.
  intro h_cont
  -- Milestone 2: Deduce that `c` satisfies the punctured `ε`-`δ` limit definition at `0`.
  have h_lim : ∃ L : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℝ, 0 < |x| → |x| < δ → |Real.sin (1 / x) - L| < ε := by
    refine ⟨c, ?_⟩
    intro ε h_ε_pos
    obtain ⟨δ, h_δ_pos, h_bound⟩ := h_cont ε h_ε_pos
    refine ⟨δ, h_δ_pos, ?_⟩
    intro x h_x_abs_pos h_x_lt
    have h_x_ne : x ≠ 0 := abs_pos.mp h_x_abs_pos
    have h_dist : |x - 0| < δ := by rwa [sub_zero]
    have h_ext := h_bound x h_dist
    rwa [reciprocal_sine_ext_of_ne_zero c x h_x_ne, reciprocal_sine_ext_zero c] at h_ext
  -- Milestone 3: Contradict Proposition 1.
  exact reciprocal_sine_no_limit h_lim

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies the existence of two explicit, strictly positive, non-constant sequences
converging to `0` along which `Real.sin (1 / x)` takes the distinct constant values
`1` and `0`.
-/
lemma reciprocal_sine_sequences_witness :
    ∃ (x y : ℕ → ℝ),
      (∀ n : ℕ, 0 < x n) ∧
      (∀ n : ℕ, 0 < y n) ∧
      (∀ n : ℕ, Real.sin (1 / x n) = 1) ∧
      (∀ n : ℕ, Real.sin (1 / y n) = 0) ∧
      (∀ δ : ℝ, 0 < δ → ∃ n : ℕ, |x n| < δ ∧ |y n| < δ) ∧
      x 0 ≠ x 1 ∧
      y 0 ≠ y 1 := by
  refine ⟨seq_one, seq_zero, seq_one_pos, seq_zero_pos, sin_inv_seq_one, sin_inv_seq_zero,
    exists_seq_pair_lt, ?_, ?_⟩
  · -- Verify `seq_one 0 ≠ seq_one 1`.
    unfold seq_one
    intro h_eq
    have h_pi : 0 < Real.pi := Real.pi_pos
    have h_d0 : 0 < Real.pi / 2 + 2 * Real.pi * (((0 : ℕ) : ℝ) + 1) := seq_one_denom_pos 0
    have h_d1 : 0 < Real.pi / 2 + 2 * Real.pi * (((1 : ℕ) : ℝ) + 1) := seq_one_denom_pos 1
    field_simp [ne_of_gt h_d0, ne_of_gt h_d1] at h_eq
    norm_num at h_eq
  · -- Verify `seq_zero 0 ≠ seq_zero 1`.
    unfold seq_zero
    intro h_eq
    have h_pi : 0 < Real.pi := Real.pi_pos
    have h_d0 : 0 < Real.pi * (((0 : ℕ) : ℝ) + 1) := seq_zero_denom_pos 0
    have h_d1 : 0 < Real.pi * (((1 : ℕ) : ℝ) + 1) := seq_zero_denom_pos 1
    field_simp [ne_of_gt h_d0, ne_of_gt h_d1] at h_eq
    norm_num at h_eq

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.reciprocal_sine_ext_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_sine_ext_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.reciprocal_sine_ext_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_sine_ext_of_ne_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.reciprocal_sine_no_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_sine_no_limit

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.reciprocal_sine_ext_not_continuous_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_sine_ext_not_continuous_at_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.reciprocal_sine_sequences_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_sine_sequences_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
