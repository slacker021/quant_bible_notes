-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Volume: Mathematics / Real Analysis 1 / Module 5 - Differentiation
# Chapter: Chapter 1 - Differentiable Functions
# Target: Proposition: Differentiability Properties of Modulated Sine Functions
# Markdown Proof: [[Proof of the Differentiability Properties of the Modulated Sine Functions]]
# Primary Source: Abbott, *Understanding Analysis*, 2nd ed., 2015, Section 5.2 (ISBN: 978-1-4939-2711-1)
# Signature Fidelity Note: Every premise matches the Markdown statement 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the first modulated sine function $f(x) = x \sin(1/x)$ for $x \neq 0$ and $f(0) = 0$.

**Reference:** Abbott, *Understanding Analysis*, 2nd ed., 2015, Section 5.2
(ISBN: 978-1-4939-2711-1).
-/
noncomputable def modulatedSine1 (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.sin (1 / x)

/--
Defines the second modulated sine function $g(x) = x^2 \sin(1/x)$ for $x \neq 0$ and $g(0) = 0$.

**Reference:** Abbott, *Understanding Analysis*, 2nd ed., 2015, Section 5.2
(ISBN: 978-1-4939-2711-1).
-/
noncomputable def modulatedSine2 (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

/--
Verifies that `modulatedSine1` reduces to $x \sin(1/x)$ for all $x \neq 0$.
-/
lemma modulatedSine1_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    modulatedSine1 x = x * Real.sin (1 / x) := by
  simp [modulatedSine1, hx]

/--
Verifies that `modulatedSine2` reduces to $x^2 \sin(1/x)$ for all $x \neq 0$.
-/
lemma modulatedSine2_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    modulatedSine2 x = x ^ 2 * Real.sin (1 / x) := by
  simp [modulatedSine2, hx]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that $a_n = 1 / (2 \pi n)$ converges to $0$ as $n \to \infty$.
-/
private lemma tendsto_inv_two_pi_nat :
    Tendsto (fun n : ℕ => 1 / (2 * Real.pi * (n : ℝ))) atTop (𝓝 0) := by
  have h_pos : 0 < 2 * Real.pi := by positivity
  have h_atTop : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop h_pos tendsto_natCast_atTop_atTop
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp h_atTop

/--
Establishes that $b_n = 1 / (2 \pi n + \pi / 2)$ converges to $0$ as $n \to \infty$.
-/
private lemma tendsto_inv_two_pi_nat_add_half_pi :
    Tendsto (fun n : ℕ => 1 / (2 * Real.pi * (n : ℝ) + Real.pi / 2)) atTop (𝓝 0) := by
  have h_pos : 0 < 2 * Real.pi := by positivity
  have h_mul : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop h_pos tendsto_natCast_atTop_atTop
  have h_atTop : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ) + Real.pi / 2) atTop atTop :=
    h_mul.atTop_add tendsto_const_nhds
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp h_atTop

/--
Establishes that $v_n = 1 / ((2n + 1)\pi)$ converges to $0$ as $n \to \infty$.
-/
private lemma tendsto_inv_odd_pi_nat :
    Tendsto (fun n : ℕ => 1 / ((2 * (n : ℝ) + 1) * Real.pi)) atTop (𝓝 0) := by
  have h_pos : 0 < 2 * Real.pi := by positivity
  have h_mul : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop h_pos tendsto_natCast_atTop_atTop
  have h_atTop : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ) + Real.pi) atTop atTop :=
    h_mul.atTop_add tendsto_const_nhds
  have h_eq : (fun n : ℕ => 1 / ((2 * (n : ℝ) + 1) * Real.pi)) =
      fun n : ℕ => (2 * Real.pi * (n : ℝ) + Real.pi)⁻¹ := by
    ext n; ring_nf
  rw [h_eq]
  exact tendsto_inv_atTop_zero.comp h_atTop

/--
Computes the derivative of `modulatedSine2` at any non-zero point $x \neq 0$.
-/
private lemma hasDerivAt_modulatedSine2_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt modulatedSine2 (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
  have h_eq : modulatedSine2 =ᶠ[𝓝 x] fun y => y ^ 2 * Real.sin (1 / y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact modulatedSine2_of_ne_zero hy
  have h_inv : HasDerivAt (fun y : ℝ => 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have h_sin : HasDerivAt (fun y : ℝ => Real.sin (1 / y))
      (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) x :=
    (Real.hasDerivAt_sin (1 / x)).comp x h_inv
  have h_sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h_prod : HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin (1 / y))
      (2 * x * Real.sin (1 / x) + x ^ 2 * (Real.cos (1 / x) * (-(x ^ 2)⁻¹))) x :=
    h_sq.mul h_sin
  have h_simp : 2 * x * Real.sin (1 / x) + x ^ 2 * (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) =
      2 * x * Real.sin (1 / x) - Real.cos (1 / x) := by
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    field_simp [hx2]
    ring
  rw [h_simp] at h_prod
  exact h_prod.congr_of_eventuallyEq h_eq

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that $f(x) = x \sin(1/x)$ (with $f(0) = 0$) is continuous everywhere on $\mathbb{R}$,
but is not differentiable at $x = 0$.
-/
theorem modulatedSine1_continuous_and_not_differentiableAt_zero :
    Continuous modulatedSine1 ∧ ¬ DifferentiableAt ℝ modulatedSine1 0 := by
  constructor
  · -- Milestone 1: Continuity of `modulatedSine1` everywhere on `ℝ`.
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt]
      have h0 : modulatedSine1 0 = 0 := by simp [modulatedSine1]
      rw [h0]
      -- Squeeze via `|modulatedSine1 y| ≤ |y|`.
      refine squeeze_zero_norm (fun y => ?_)
        (by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
      by_cases hy : y = 0
      · simp [modulatedSine1, hy]
      · rw [modulatedSine1_of_ne_zero hy, Real.norm_eq_abs, abs_mul]
        calc
          |y| * |Real.sin (1 / y)| ≤ |y| * 1 := by
            gcongr
            exact Real.abs_sin_le_one (1 / y)
          _ = |y| := mul_one |y|
    · -- For `x ≠ 0`, `modulatedSine1` locally equals `y ↦ y * sin (1 / y)`.
      have h_eq : modulatedSine1 =ᶠ[𝓝 x] fun y => y * Real.sin (1 / y) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact modulatedSine1_of_ne_zero hy
      have h_cont : ContinuousAt (fun y : ℝ => y * Real.sin (1 / y)) x := by
        refine continuousAt_id.mul ?_
        exact Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx)
      exact h_cont.congr h_eq.symm
  · -- Milestone 2: Non-differentiability of `modulatedSine1` at `0`.
    intro h_diff
    have h_slope : Tendsto (fun h : ℝ => (modulatedSine1 h - modulatedSine1 0) / h)
        (𝓝[≠] 0) (𝓝 (deriv modulatedSine1 0)) := by
      have h_hd : HasDerivAt modulatedSine1 (deriv modulatedSine1 0) 0 := h_diff.hasDerivAt
      simpa [slope_def_field, div_eq_inv_mul] using h_hd.tendsto_slope_zero
    -- Sequence 1: `a n = 1 / (2 * π * (n + 1))` gives slope `sin (2 * π * (n + 1)) = 0`.
    let a : ℕ → ℝ := fun n => 1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
    have ha_ne : ∀ n : ℕ, a n ≠ 0 := by
      intro n
      have h_pos : 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
      exact one_div_ne_zero (ne_of_gt h_pos)
    have ha_tendsto : Tendsto a atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a
        (tendsto_inv_two_pi_nat.comp (tendsto_add_atTop_nat 1))
        (Eventually.of_forall ha_ne)
    have h_lim_a : Tendsto (fun n => (modulatedSine1 (a n) - modulatedSine1 0) / a n)
        atTop (𝓝 (deriv modulatedSine1 0)) := h_slope.comp ha_tendsto
    have h_eq_a : (fun n => (modulatedSine1 (a n) - modulatedSine1 0) / a n) = fun _ => 0 := by
      ext n
      have hne := ha_ne n
      rw [modulatedSine1_of_ne_zero hne,
        show modulatedSine1 0 = 0 by simp [modulatedSine1], sub_zero]
      rw [mul_div_cancel_left₀ _ hne]
      change Real.sin (1 / (1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)))) = 0
      rw [one_div_one_div]
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        Real.sin_int_mul_pi (2 * ((n + 1 : ℕ) : ℤ))
    rw [h_eq_a] at h_lim_a
    have h_deriv_zero : deriv modulatedSine1 0 = 0 :=
      tendsto_nhds_unique h_lim_a tendsto_const_nhds
    -- Sequence 2: `b n = 1 / (2 * π * n + π / 2)` gives slope `sin (2 * π * n + π / 2) = 1`.
    let b : ℕ → ℝ := fun n => 1 / (2 * Real.pi * (n : ℝ) + Real.pi / 2)
    have hb_ne : ∀ n : ℕ, b n ≠ 0 := by
      intro n
      have h_pos : 0 < 2 * Real.pi * (n : ℝ) + Real.pi / 2 := by positivity
      exact one_div_ne_zero (ne_of_gt h_pos)
    have hb_tendsto : Tendsto b atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b
        tendsto_inv_two_pi_nat_add_half_pi
        (Eventually.of_forall hb_ne)
    have h_lim_b : Tendsto (fun n => (modulatedSine1 (b n) - modulatedSine1 0) / b n)
        atTop (𝓝 (deriv modulatedSine1 0)) := h_slope.comp hb_tendsto
    have h_eq_b : (fun n => (modulatedSine1 (b n) - modulatedSine1 0) / b n) = fun _ => 1 := by
      ext n
      have hne := hb_ne n
      rw [modulatedSine1_of_ne_zero hne,
        show modulatedSine1 0 = 0 by simp [modulatedSine1], sub_zero]
      rw [mul_div_cancel_left₀ _ hne]
      change Real.sin (1 / (1 / (2 * Real.pi * (n : ℝ) + Real.pi / 2))) = 1
      rw [one_div_one_div, Real.sin_add_pi_div_two]
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        Real.cos_int_mul_two_pi (n : ℤ)
    rw [h_eq_b] at h_lim_b
    have h_deriv_one : deriv modulatedSine1 0 = 1 :=
      tendsto_nhds_unique h_lim_b tendsto_const_nhds
    linarith

/--
Establishes that $g(x) = x^2 \sin(1/x)$ (with $g(0) = 0$) is differentiable everywhere on
$\mathbb{R}$ with $g'(0) = 0$, while its derivative $g'$ is discontinuous at $x = 0$.
-/
theorem modulatedSine2_differentiable_and_deriv_discontinuous_at_zero :
    Differentiable ℝ modulatedSine2 ∧
    deriv modulatedSine2 0 = 0 ∧
    ¬ ContinuousAt (deriv modulatedSine2) 0 := by
  -- Milestone 1: Differentiability at `0` with derivative `0`.
  have h_deriv_zero : HasDerivAt modulatedSine2 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun h => ?_)
      (by
        simpa using
          (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    by_cases hh : h = 0
    · simp [modulatedSine2, hh]
    · simp only [smul_eq_mul, modulatedSine2, ite_true, ite_false, hh, zero_add, sub_zero]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
      calc
        |h|⁻¹ * (|h ^ 2| * |Real.sin (1 / h)|) = |h| * |Real.sin (1 / h)| := by
          rw [abs_pow, sq]
          have h_abs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh
          field_simp [h_abs_ne]
        _ ≤ |h| * 1 := by
          gcongr
          exact Real.abs_sin_le_one (1 / h)
        _ = |h| := mul_one |h|
  have h_deriv_val_zero : deriv modulatedSine2 0 = 0 := h_deriv_zero.deriv
  refine ⟨?_, h_deriv_val_zero, ?_⟩
  · -- Milestone 2: Global differentiability of `modulatedSine2`.
    intro x
    by_cases hx : x = 0
    · subst hx
      exact h_deriv_zero.differentiableAt
    · exact (hasDerivAt_modulatedSine2_of_ne_zero hx).differentiableAt
  · -- Milestone 3: Discontinuity of `deriv modulatedSine2` at `0`.
    intro h_cont
    have h_tendsto : Tendsto (deriv modulatedSine2) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt, h_deriv_val_zero] using h_cont
    -- Sequence 1: `u n = 1 / (2 * π * (n + 1))` gives `deriv g (u n) = -1`.
    let u : ℕ → ℝ := fun n => 1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := by
      intro n
      have h_pos : 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
      exact one_div_ne_zero (ne_of_gt h_pos)
    have hu_tendsto : Tendsto u atTop (𝓝 0) :=
      tendsto_inv_two_pi_nat.comp (tendsto_add_atTop_nat 1)
    have h_lim_u : Tendsto (fun n => deriv modulatedSine2 (u n)) atTop (𝓝 0) :=
      h_tendsto.comp hu_tendsto
    have h_eq_u : (fun n => deriv modulatedSine2 (u n)) = fun _ => (-1 : ℝ) := by
      ext n
      rw [(hasDerivAt_modulatedSine2_of_ne_zero (hu_ne n)).deriv]
      change 2 * u n * Real.sin (1 / (1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)))) -
          Real.cos (1 / (1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)))) = -1
      rw [one_div_one_div]
      have h_sin : Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) = 0 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          Real.sin_int_mul_pi (2 * ((n + 1 : ℕ) : ℤ))
      have h_cos : Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) = 1 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          Real.cos_int_mul_two_pi ((n + 1 : ℕ) : ℤ)
      rw [h_sin, h_cos]
      ring
    rw [h_eq_u] at h_lim_u
    have h_zero_eq_neg_one : (0 : ℝ) = -1 :=
      tendsto_nhds_unique h_lim_u tendsto_const_nhds
    norm_num at h_zero_eq_neg_one

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
-- Exemption Note: `modulatedSine1_continuous_and_not_differentiableAt_zero` and
-- `modulatedSine2_differentiable_and_deriv_discontinuous_at_zero` are unconditional
-- propositions over canonical `ℝ` with zero `Prop` premises (Exemption 2 in
-- Lean 4 General Conventions). We certify concrete non-degeneracy of both functions below.
/--
Certifies that both `modulatedSine1` and `modulatedSine2` are non-constant on `ℝ`.
-/
lemma modulatedSineFunctions_witness :
    (∃ x₁ x₂ : ℝ, modulatedSine1 x₁ ≠ modulatedSine1 x₂) ∧
    (∃ x₁ x₂ : ℝ, modulatedSine2 x₁ ≠ modulatedSine2 x₂) := by
  have hx : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  have hsin : Real.sin (1 / (2 / Real.pi)) = 1 := by
    rw [one_div_div, Real.sin_pi_div_two]
  constructor
  · refine ⟨0, 2 / Real.pi, ?_⟩
    rw [show modulatedSine1 0 = 0 by simp [modulatedSine1],
      modulatedSine1_of_ne_zero hx, hsin, mul_one]
    exact hx.symm
  · refine ⟨0, 2 / Real.pi, ?_⟩
    rw [show modulatedSine2 0 = 0 by simp [modulatedSine2],
      modulatedSine2_of_ne_zero hx, hsin, mul_one]
    exact (pow_ne_zero 2 hx).symm

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.modulatedSine1_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulatedSine1_of_ne_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.modulatedSine2_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulatedSine2_of_ne_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.modulatedSine1_continuous_and_not_differentiableAt_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulatedSine1_continuous_and_not_differentiableAt_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.modulatedSine2_differentiable_and_deriv_discontinuous_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulatedSine2_differentiable_and_deriv_discontinuous_at_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.modulatedSineFunctions_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulatedSineFunctions_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
