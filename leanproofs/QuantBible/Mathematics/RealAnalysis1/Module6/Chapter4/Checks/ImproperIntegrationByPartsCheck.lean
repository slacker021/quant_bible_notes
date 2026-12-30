import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperIntegrationByParts

/-!
# Audit and Counterexample File
# Target: Integration by Parts for Improper Integrals
# Primary Module: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperIntegrationByParts
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter Topology MeasureTheory intervalIntegral

/--
Hypothesis-sensitivity counterexample demonstrating that dropping the boundary-limit
assumption `Tendsto (fun x => u x * v x) atTop (𝓝 L)` allows `∫_0^B u'v → 0` while
`∫_0^B uv' = B` fails to converge to any finite real number.
-/
lemma ibp_missing_boundary_limit_counterexample :
    ∃ (a : ℝ) (u v u' v' : ℝ → ℝ) (I₁ : ℝ),
      (∀ x ∈ Set.Ici a, HasDerivAt u (u' x) x) ∧
      (∀ x ∈ Set.Ici a, HasDerivAt v (v' x) x) ∧
      ContinuousOn u' (Set.Ici a) ∧
      ContinuousOn v' (Set.Ici a) ∧
      Tendsto (fun B => ∫ x in a..B, u' x * v x) atTop (𝓝 I₁) ∧
      ¬ ∃ I₂ : ℝ, Tendsto (fun B => ∫ x in a..B, u x * v' x) atTop (𝓝 I₂) := by
  refine ⟨0, fun _ => 1, id, fun _ => 0, fun _ => 1, 0,
    fun x _ => hasDerivAt_const x 1,
    fun x _ => hasDerivAt_id x,
    continuousOn_const,
    continuousOn_const,
    by simp,
    ?_⟩
  rintro ⟨I₂, h_lim⟩
  have h_eq : (fun B : ℝ => ∫ x in (0 : ℝ)..B, (1 : ℝ) * 1) = id := by
    ext B
    simp
  rw [h_eq] at h_lim
  have h_ge : ∀ᶠ B in atTop, I₂ + 1 ≤ B := eventually_ge_atTop (I₂ + 1)
  have h_lt : ∀ᶠ B in atTop, B < I₂ + 1 :=
    h_lim.eventually (Iio_mem_nhds (by linarith))
  rcases (h_ge.and h_lt).exists with ⟨B, hB1, hB2⟩
  linarith

/--
Smoke test verifying that automated solvers cannot derive a contradiction from
the hypotheses of `improper_integration_by_parts_infinite`.
-/
example
    (a : ℝ)
    (u v u' v' : ℝ → ℝ)
    (L I₁ : ℝ)
    (hu_deriv : ∀ x ∈ Set.Ici a, HasDerivAt u (u' x) x)
    (hv_deriv : ∀ x ∈ Set.Ici a, HasDerivAt v (v' x) x)
    (hu'_cont : ContinuousOn u' (Set.Ici a))
    (hv'_cont : ContinuousOn v' (Set.Ici a))
    (h_prod_lim : Tendsto (fun x => u x * v x) atTop (𝓝 L))
    (h_int_lim : Tendsto (fun B => ∫ x in a..B, u' x * v x) atTop (𝓝 I₁)) :
    Tendsto (fun B => ∫ x in a..B, u x * v' x) atTop (𝓝 ((L - u a * v a) - I₁)) := by
  fail_if_success linarith
  exact improper_integration_by_parts_infinite a u v u' v' L I₁
    hu_deriv hv_deriv hu'_cont hv'_cont h_prod_lim h_int_lim

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.ibp_missing_boundary_limit_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ibp_missing_boundary_limit_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
