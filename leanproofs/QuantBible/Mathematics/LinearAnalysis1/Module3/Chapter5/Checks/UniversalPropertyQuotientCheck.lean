import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.UniversalPropertyQuotient

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.UniversalPropertyQuotient
# Markdown Proof: [[Proof of Universal Property of Quotient Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping `U ≤ ker T` breaks existence of the induced linear map `S`:
-- take `V = W = ℝ`, `U = ⊤`, and `T = id`.
/--
Certifies that the kernel-inclusion hypothesis `U ≤ LinearMap.ker T` in
`universal_property_quotient` is necessary: for `U = ⊤` and `T = LinearMap.id` on `ℝ`,
`U ≰ ker T` and no linear map `S : (ℝ ⧸ ⊤) →ₗ[ℝ] ℝ` satisfies `S ∘ U.mkQ = T`.
-/
lemma universal_property_quotient_sensitivity_counterexample :
    ∃ (U : Submodule ℝ ℝ) (T : ℝ →ₗ[ℝ] ℝ),
      ¬ (U ≤ LinearMap.ker T) ∧
      ¬ ∃ S : (ℝ ⧸ U) →ₗ[ℝ] ℝ, S.comp U.mkQ = T := by
  refine ⟨⊤, LinearMap.id, ?_, ?_⟩
  · intro h_le
    have h_mem : (1 : ℝ) ∈ LinearMap.ker (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := h_le trivial
    change (1 : ℝ) = 0 at h_mem
    norm_num at h_mem
  · intro h_ex
    have h_id_zero : (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = 0 :=
      (universal_property_quotient_top (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).mp h_ex
    have h_one : (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 = 0 := by
      rw [h_id_zero]
      rfl
    change (1 : ℝ) = 0 at h_one
    norm_num at h_one

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (U : Submodule F V)
    (T : V →ₗ[F] W)
    (hU : U ≤ LinearMap.ker T) : True := by
  have _ := hU
  fail_if_success
    (have _ : ¬ (∃! S : (V ⧸ U) →ₗ[F] W, S.comp U.mkQ = T) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! S : (V ⧸ U) →ₗ[F] W, S.comp U.mkQ = T) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks.universal_property_quotient_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_quotient_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks
