import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.CauchysMeanValueTheorem

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.CauchysMeanValueTheorem
# Markdown Proof: [[Proof of Cauchy's Generalized Finite-Increment Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the differentiability premise `hfdiff : DifferentiableOn ℝ f (Set.Ioo a b)` and exhibits
-- `f x = |x|`, `g x = x` on `[-1, 2]`, where `(f 2 - f (-1)) * deriv g c = 1` while
-- `(g 2 - g (-1)) * deriv f c = 3 * deriv f c`, requiring `deriv f c = 1 / 3`,
-- whereas `deriv (fun x => |x|) c` only takes values `-1`, `0`, or `1`.
/--
Demonstrates that removing the open-interval differentiability premise on `f` admits the
concrete continuous functions `f x = |x|` and `g x = x` on `[-1, 2]` (with `g` differentiable
on `(-1, 2)`) for which no `c ∈ (-1, 2)` satisfies
`(f 2 - f (-1)) * deriv g c = (g 2 - g (-1)) * deriv f c`.
-/
lemma cauchys_mean_value_theorem_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      ContinuousOn g (Set.Icc a b) ∧
      DifferentiableOn ℝ g (Set.Ioo a b) ∧
      ¬ ∃ c ∈ Set.Ioo a b, (f b - f a) * deriv g c = (g b - g a) * deriv f c := by
  refine ⟨fun x => |x|, fun x => x, -1, 2, by norm_num, continuous_abs.continuousOn,
    continuous_id.continuousOn, differentiable_id.differentiableOn, ?_⟩
  rintro ⟨c, _, hc⟩
  have hgd : deriv (fun x : ℝ => x) c = 1 := (hasDerivAt_id c).deriv
  rw [hgd] at hc
  have hsimp : (|(2 : ℝ)| - |(-1 : ℝ)|) * 1 = 1 := by norm_num
  have hgsub : (2 : ℝ) - (-1) = 3 := by norm_num
  rw [hsimp, hgsub] at hc
  rcases lt_trichotomy c 0 with hneg | hzero | hpos
  · have hd : HasDerivAt (fun x : ℝ => |x|) (-1) c := by
      have h_eq : (fun x : ℝ => |x|) =ᶠ[nhds c] (fun x : ℝ => -x) := by
        filter_upwards [gt_mem_nhds hneg] with x hx
        exact abs_of_neg hx
      exact (hasDerivAt_neg c).congr_of_eventuallyEq h_eq
    rw [hd.deriv] at hc
    norm_num at hc
  · subst hzero
    have hnot : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
      intro hd
      have hR : HasDerivWithinAt (fun x : ℝ => |x|) 1 (Set.Ici 0) 0 := by
        have h_eq : Set.EqOn (fun x : ℝ => |x|) (fun x : ℝ => x) (Set.Ici 0) :=
          fun x hx => abs_of_nonneg hx
        exact (hasDerivWithinAt_id 0 (Set.Ici 0)).congr h_eq (by simp)
      have hL : HasDerivWithinAt (fun x : ℝ => |x|) (-1) (Set.Iic 0) 0 := by
        have h_eq : Set.EqOn (fun x : ℝ => |x|) (fun x : ℝ => -x) (Set.Iic 0) :=
          fun x hx => abs_of_nonpos hx
        exact (hasDerivWithinAt_id 0 (Set.Iic 0)).neg.congr h_eq (by simp)
      have h1 : deriv (fun x : ℝ => |x|) 0 = 1 :=
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
          (hR.derivWithin (uniqueDiffWithinAt_Ici 0))
      have h2 : deriv (fun x : ℝ => |x|) 0 = -1 :=
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
          (hL.derivWithin (uniqueDiffWithinAt_Iic 0))
      linarith
    rw [deriv_zero_of_not_differentiableAt hnot] at hc
    norm_num at hc
  · have hd : HasDerivAt (fun x : ℝ => |x|) 1 c := by
      have h_eq : (fun x : ℝ => |x|) =ᶠ[nhds c] (fun x : ℝ => x) := by
        filter_upwards [lt_mem_nhds hpos] with x hx
        exact abs_of_pos hx
      exact (hasDerivAt_id c).congr_of_eventuallyEq h_eq
    rw [hd.deriv] at hc
    norm_num at hc

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (hab : a < b)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hgcont : ContinuousOn g (Set.Icc a b))
    (hfdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hgdiff : DifferentiableOn ℝ g (Set.Ioo a b)) : True := by
  have _ : a < b ∧ ContinuousOn f (Set.Icc a b) ∧ ContinuousOn g (Set.Icc a b) ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧ DifferentiableOn ℝ g (Set.Ioo a b) :=
    ⟨hab, hfcont, hgcont, hfdiff, hgdiff⟩
  fail_if_success
    (have _ : ¬ ∃ c ∈ Set.Ioo a b, (f b - f a) * deriv g c = (g b - g a) * deriv f c := by aesop)
  fail_if_success
    (have _ : ¬ ∃ c ∈ Set.Ioo a b, (f b - f a) * deriv g c = (g b - g a) * deriv f c := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.cauchys_mean_value_theorem_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchys_mean_value_theorem_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
