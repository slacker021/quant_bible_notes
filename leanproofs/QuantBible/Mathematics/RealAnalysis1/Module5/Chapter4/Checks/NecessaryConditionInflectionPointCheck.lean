import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.NecessaryConditionInflectionPoint

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.NecessaryConditionInflectionPoint
# Markdown Proof: [[Proof of Necessary Condition for an Inflection Point]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the second-differentiability premise `hdiff2 : DifferentiableAt ℝ (deriv f) c`
-- and exhibits `f(x) = x * |x|` at `c = 0`: differentiable everywhere, concave on `[-1, 0]`,
-- convex on `[0, 1]`, yet `deriv f = fun x => 2 * |x|` is not differentiable at `0`.
/--
Demonstrates that removing `DifferentiableAt ℝ (deriv f) c` allows a differentiable
inflection point `c = 0` for `f(x) = x * |x|` whose first derivative `2 * |x|` is
not differentiable at `0`.
-/
lemma necessary_condition_inflection_point_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (c : ℝ),
      (∀ᶠ x in 𝓝 c, DifferentiableAt ℝ f x) ∧
      IsInflectionPoint f c ∧
      ¬ DifferentiableAt ℝ (deriv f) c := by
  let f : ℝ → ℝ := fun x => x * |x|
  have hderiv0 : HasDerivAt f 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsimp : (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) = fun t => |t| := by
      ext t
      by_cases ht : t = 0
      · simp [ht, f]
      · simp [f, smul_eq_mul, inv_mul_cancel_left₀ ht]
    rw [hsimp]
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨f, 0, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun x => by
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · have heq : f =ᶠ[𝓝 x] fun y => - y ^ 2 := by
          filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Set.Iio 0 from hneg)] with y hy
          dsimp only [f]
          rw [abs_of_neg (show y < 0 from hy)]; ring
        exact (differentiableAt_pow 2).neg.congr_of_eventuallyEq heq
      · exact hderiv0.differentiableAt
      · have heq : f =ᶠ[𝓝 x] fun y => y ^ 2 := by
          filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Set.Ioi 0 from hpos)] with y hy
          dsimp only [f]
          rw [abs_of_pos (show 0 < y from hy)]; ring
        exact (differentiableAt_pow 2).congr_of_eventuallyEq heq)
  · refine ⟨1, by norm_num, Or.inr ⟨?_, ?_⟩⟩
    · refine ⟨convex_Icc _ _, ?_⟩
      intro x hx y hy a b ha hb hab
      dsimp only [f, smul_eq_mul]
      rw [abs_of_nonpos hx.2, abs_of_nonpos hy.2,
          abs_of_nonpos (by nlinarith [hx.2, hy.2])]
      have hnonneg : 0 ≤ a * b * (x - y) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
      have hid : (a * x + b * y) * -(a * x + b * y) - (a * (x * -x) + b * (y * -y)) =
          a * b * (x - y) ^ 2 := by
        rw [show b = 1 - a by linarith]; ring
      linarith
    · refine ⟨convex_Icc _ _, ?_⟩
      intro x hx y hy a b ha hb hab
      dsimp only [f, smul_eq_mul]
      rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1,
          abs_of_nonneg (by nlinarith [hx.1, hy.1])]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · intro hdiff2
    have hderiv_eq : deriv f = fun x => 2 * |x| := by
      ext x
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · have heq : f =ᶠ[𝓝 x] fun y => - y ^ 2 := by
          filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Set.Iio 0 from hneg)] with y hy
          dsimp only [f]; rw [abs_of_neg (show y < 0 from hy)]; ring
        rw [heq.deriv_eq]
        simp [abs_of_neg hneg]
      · rw [hderiv0.deriv]; simp
      · have heq : f =ᶠ[𝓝 x] fun y => y ^ 2 := by
          filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Set.Ioi 0 from hpos)] with y hy
          dsimp only [f]; rw [abs_of_pos (show 0 < y from hy)]; ring
        rw [heq.deriv_eq]
        simp [abs_of_pos hpos]
    rw [hderiv_eq] at hdiff2
    have habs : HasDerivAt (fun x : ℝ => |x|) (deriv (fun x : ℝ => |x|) 0) 0 := by
      have hd : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
        simpa using hdiff2.const_mul (1 / 2 : ℝ)
      exact hd.hasDerivAt
    have hR : deriv (fun x : ℝ => |x|) 0 = 1 := by
      have htend : Tendsto (fun t : ℝ => t⁻¹ • (|0 + t| - |0|)) (𝓝[>] 0)
          (𝓝 (deriv (fun x : ℝ => |x|) 0)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp habs).mono_left
          (nhdsWithin_mono 0 (fun _ hy => ne_of_gt hy))
      have hev : (fun t : ℝ => t⁻¹ • (|0 + t| - |0|)) =ᶠ[𝓝[>] 0] fun _ => (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [abs_of_pos (show 0 < t from ht), smul_eq_mul,
              inv_mul_cancel₀ (ne_of_gt (show 0 < t from ht))]
      exact tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds
    have hL : deriv (fun x : ℝ => |x|) 0 = -1 := by
      have htend : Tendsto (fun t : ℝ => t⁻¹ • (|0 + t| - |0|)) (𝓝[<] 0)
          (𝓝 (deriv (fun x : ℝ => |x|) 0)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp habs).mono_left
          (nhdsWithin_mono 0 (fun _ hy => ne_of_lt hy))
      have hev : (fun t : ℝ => t⁻¹ • (|0 + t| - |0|)) =ᶠ[𝓝[<] 0] fun _ => (-1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [abs_of_neg (show t < 0 from ht), smul_eq_mul,
              inv_mul_cancel₀ (ne_of_lt (show t < 0 from ht))]
      exact tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f : ℝ → ℝ)
    (c : ℝ)
    (hdiff : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ f x)
    (hdiff2 : DifferentiableAt ℝ (deriv f) c)
    (hinf : IsInflectionPoint f c) : True := by
  have _ :
      (∀ᶠ x in 𝓝 c, DifferentiableAt ℝ f x) ∧
      DifferentiableAt ℝ (deriv f) c ∧
      IsInflectionPoint f c :=
    ⟨hdiff, hdiff2, hinf⟩
  fail_if_success
    (have _ : deriv (deriv f) c ≠ 0 := by aesop)
  fail_if_success
    (have _ : deriv (deriv f) c ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.necessary_condition_inflection_point_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms necessary_condition_inflection_point_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
