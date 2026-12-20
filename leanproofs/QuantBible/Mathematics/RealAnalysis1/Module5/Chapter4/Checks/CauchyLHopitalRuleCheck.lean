import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.CauchyLHopitalRule

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.CauchyLHopitalRule
# Markdown Proof: [[Proof of the Cauchy-L'Hôpital Indeterminate Ratio Rule]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open Filter Topology Set

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `0/0` boundary limit premise `hfa : Tendsto f (𝓝[>] a) (𝓝 0)`:
-- take `f x = 1`, `g x = x` on `(0, 1)` with `A = 0`.
-- Then `deriv f x / deriv g x = 0 → 0` and `g x → 0`, yet `f x / g x = 1 / x` does NOT tend to `0`.
/--
Demonstrates that removing the premise `Tendsto f (𝓝[>] a) (𝓝 0)` from
`cauchy_lhopital_zero_right` admits the concrete functions `f x = 1` and `g x = x`
on `(0, 1)` with `A = 0`, where `deriv f x / deriv g x → 0` and `g x → 0`,
yet `f x / g x` does not converge to `0` as `x → 0⁺`.
-/
lemma cauchy_lhopital_zero_right_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (a b A : ℝ),
      a < b ∧
      DifferentiableOn ℝ f (Ioo a b) ∧
      DifferentiableOn ℝ g (Ioo a b) ∧
      (∀ x ∈ Ioo a b, deriv g x ≠ 0) ∧
      Tendsto g (𝓝[>] a) (𝓝 0) ∧
      Tendsto (fun x => deriv f x / deriv g x) (𝓝[>] a) (𝓝 A) ∧
      ¬ Tendsto (fun x => f x / g x) (𝓝[>] a) (𝓝 A) := by
  refine ⟨fun _ => 1, fun x => x, 0, 1, 0, by norm_num,
    differentiableOn_const 1,
    differentiable_id.differentiableOn,
    ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [deriv_id'']
    norm_num
  · have h0 : Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := continuous_id.continuousAt.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  · have h_eq : (fun x : ℝ => deriv (fun _ : ℝ => (1 : ℝ)) x / deriv (fun t : ℝ => t) x) =
        (fun _ : ℝ => (0 : ℝ)) := by
      ext x
      rw [deriv_const, deriv_id'']
      norm_num
    rw [h_eq]
    exact tendsto_const_nhds
  · intro h
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 : ℝ) / x < 1 := by
      have := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      exact this
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (0 : ℝ) < x :=
      self_mem_nhdsWithin
    have hfalse : ∀ᶠ x in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      have : (1 : ℝ) < 1 / x := by
        rw [lt_div_iff₀ hx3]
        linarith
      linarith
    exact (Filter.eventually_false_iff_eq_bot.mp hfalse |> fun hbot =>
      (nhdsGT_neBot (0 : ℝ)).ne hbot)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f g : ℝ → ℝ)
    (a b A : ℝ)
    (hab : a < b)
    (hfdiff : DifferentiableOn ℝ f (Ioo a b))
    (hgdiff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hlim : Tendsto (fun x => deriv f x / deriv g x) (𝓝[>] a) (𝓝 A)) : True := by
  have _ : a < b ∧ DifferentiableOn ℝ f (Ioo a b) ∧ DifferentiableOn ℝ g (Ioo a b) ∧
      (∀ x ∈ Ioo a b, deriv g x ≠ 0) ∧ Tendsto f (𝓝[>] a) (𝓝 0) ∧
      Tendsto g (𝓝[>] a) (𝓝 0) ∧
      Tendsto (fun x => deriv f x / deriv g x) (𝓝[>] a) (𝓝 A) :=
    ⟨hab, hfdiff, hgdiff, hg', hfa, hga, hlim⟩
  fail_if_success
    (have _ : ¬ Tendsto (fun x => f x / g x) (𝓝[>] a) (𝓝 A) := by aesop)
  fail_if_success
    (have _ : ¬ Tendsto (fun x => f x / g x) (𝓝[>] a) (𝓝 A) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.cauchy_lhopital_zero_right_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_lhopital_zero_right_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
