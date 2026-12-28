import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.ElementaryAlgebraicProperties

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module6.Chapter1.ElementaryAlgebraicProperties
# Markdown Proof: [[Proof of Elementary Algebraic Properties of an Inner Product]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping conjugate symmetry permits a pairing on `ℂ` that is linear in the
-- second slot (the math convention's first slot) yet fails to satisfy `⟨u, c • v⟩ = conj c * ⟨u, v⟩`.
/--
Exhibits a concrete pairing `B : ℂ → ℂ → ℂ` given by `B u v := u * v` that is linear in its
first argument and sends `0` to `0` in both slots, yet fails conjugate homogeneity in its second
argument at `u = 1`, `v = 1`, `c = Complex.I`.
-/
lemma elementary_algebraic_properties_sensitivity_counterexample :
    ∃ B : ℂ → ℂ → ℂ,
      (∀ u₁ u₂ v : ℂ, B (u₁ + u₂) v = B u₁ v + B u₂ v) ∧
      (∀ (c : ℂ) (u v : ℂ), B (c * u) v = c * B u v) ∧
      (∀ v : ℂ, B 0 v = 0) ∧
      ¬ (∀ (c : ℂ) (u v : ℂ), B u (c * v) = starRingEnd ℂ c * B u v) := by
  refine ⟨fun u v => u * v, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ v
    ring
  · intro c u v
    ring
  · intro v
    ring
  · intro h_conj
    have h_inst := h_conj Complex.I 1 1
    simp only [mul_one, one_mul, Complex.conj_I] at h_inst
    have h_im := congr_arg Complex.im h_inst
    norm_num at h_im

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] : True := by
  fail_if_success
    (have _ : ¬ (∀ v : V, inner 𝕜 v (0 : V) = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ v : V, inner 𝕜 (0 : V) v = 0) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.Checks.elementary_algebraic_properties_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_algebraic_properties_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module6.Chapter1.Checks
