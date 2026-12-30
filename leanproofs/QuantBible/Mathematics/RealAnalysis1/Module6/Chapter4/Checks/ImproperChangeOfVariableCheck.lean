import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperChangeOfVariable

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperChangeOfVariable
# Markdown Proof: [[Proof of Change of Variable (Substitution) for Improper Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the upper boundary limit premise `h_phi_lim` and exhibits a concrete
-- strictly increasing C¹ map `φ(t) = t / 2` from `[0, 1)` into `[0, 2)` whose
-- left-hand limit at `1` equals `1 / 2 ≠ 2`.
/--
Demonstrates that removing the boundary limit condition `lim_{t → β⁻} φ(t) = b`
admits a strictly increasing `C¹` mapping from `[0, 1)` into `[0, 2)` with `φ(0) = 0`
that fails to approach `b = 2` as `t → 1⁻`.
-/
lemma improper_change_of_variable_sensitivity_counterexample :
    ∃ (a b α β : ℝ) (φ φ' : ℝ → ℝ),
      a < b ∧
      α < β ∧
      (∀ t ∈ Set.Ico α β, HasDerivWithinAt φ (φ' t) (Set.Ico α β) t) ∧
      ContinuousOn φ' (Set.Ico α β) ∧
      StrictMonoOn φ (Set.Ico α β) ∧
      φ α = a ∧
      (∀ t ∈ Set.Ico α β, φ t ∈ Set.Ico a b) ∧
      ¬ Tendsto φ (nhdsWithin β (Set.Iio β)) (nhdsWithin b (Set.Iio b)) := by
  refine ⟨0, 2, 0, 1, fun t => t / 2, fun _ => 1 / 2,
    by norm_num, by norm_num, ?_, continuousOn_const, ?_, by norm_num, ?_, ?_⟩
  · intro t _
    have h := (hasDerivAt_id t).div_const 2
    simpa using h.hasDerivWithinAt (s := Set.Ico 0 1)
  · intro x _ y _ hxy
    linarith
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro h_lim
    have h_to_two : Tendsto (fun t : ℝ => t / 2) (nhdsWithin 1 (Set.Iio 1)) (𝓝 2) :=
      h_lim.mono_right nhdsWithin_le_nhds
    have h_to_half : Tendsto (fun t : ℝ => t / 2) (nhdsWithin 1 (Set.Iio 1)) (𝓝 (1 / 2)) := by
      have h : Tendsto (fun t : ℝ => t / 2) (𝓝 1) (𝓝 (1 / 2)) :=
        (continuous_id.div_const 2).continuousAt
      exact h.mono_left nhdsWithin_le_nhds
    have h_eq : (2 : ℝ) = 1 / 2 := tendsto_nhds_unique h_to_two h_to_half
    norm_num at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a b α β L : ℝ)
    (φ φ' ψ f : ℝ → ℝ)
    (h_ab : a < b)
    (h_αβ : α < β)
    (h_phi_deriv : ∀ t ∈ Set.Ico α β, HasDerivWithinAt φ (φ' t) (Set.Ico α β) t)
    (h_phi'_cont : ContinuousOn φ' (Set.Ico α β))
    (h_phi_mono : StrictMonoOn φ (Set.Ico α β))
    (h_phi_a : φ α = a)
    (h_phi_img : ∀ t ∈ Set.Ico α β, φ t ∈ Set.Ico a b)
    (h_phi_lim : Tendsto φ (nhdsWithin β (Set.Iio β)) (nhdsWithin b (Set.Iio b)))
    (h_psi_mem : ∀ x ∈ Set.Ico a b, ψ x ∈ Set.Ico α β)
    (h_psi_right_inv : ∀ x ∈ Set.Ico a b, φ (ψ x) = x)
    (h_psi_lim : Tendsto ψ (nhdsWithin b (Set.Iio b)) (nhdsWithin β (Set.Iio β)))
    (h_f_cont : ContinuousOn f (Set.Ico a b)) : True := by
  have _ := h_ab; have _ := h_αβ; have _ := h_phi_deriv; have _ := h_phi'_cont
  have _ := h_phi_mono; have _ := h_phi_a; have _ := h_phi_img; have _ := h_phi_lim
  have _ := h_psi_mem; have _ := h_psi_right_inv; have _ := h_psi_lim; have _ := h_f_cont
  fail_if_success
    (have _ :
      ¬ (Tendsto (fun X => ∫ x in a..X, f x) (nhdsWithin b (Set.Iio b)) (𝓝 L) ↔
        Tendsto (fun Y => ∫ t in α..Y, f (φ t) * φ' t) (nhdsWithin β (Set.Iio β)) (𝓝 L)) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ (Tendsto (fun X => ∫ x in a..X, f x) (nhdsWithin b (Set.Iio b)) (𝓝 L) ↔
        Tendsto (fun Y => ∫ t in α..Y, f (φ t) * φ' t) (nhdsWithin β (Set.Iio β)) (𝓝 L)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.improper_change_of_variable_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_change_of_variable_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
