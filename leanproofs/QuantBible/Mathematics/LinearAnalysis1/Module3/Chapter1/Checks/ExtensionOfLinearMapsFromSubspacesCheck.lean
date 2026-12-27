import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.ExtensionOfLinearMapsFromSubspaces

/-!
# Audit File for: ExtensionOfLinearMapsFromSubspaces
# Markdown Proof: [[Proof of Extension of Linear Maps from Subspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping linearity of `S` (allowing an arbitrary function `U → ℝ`)
-- admits a concrete map on a proper non-trivial subspace that admits no linear extension.
/--
Demonstrates that removing the linearity assumption on the map `S : U → ℝ`
allows a concrete function on `U = {(x, 0) : x ∈ ℝ}` with `S(0, 0) = 1` that
cannot be extended to any linear map `T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ`.
-/
lemma extension_of_linear_maps_from_subspaces_sensitivity_counterexample :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ)) (S : U → ℝ),
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      ¬ (∃ T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∀ u : U, T u = S u) := by
  let proj1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let U : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker proj1
  refine ⟨U, fun _ => (1 : ℝ), ?_, ?_, ?_⟩
  · intro h_bot
    have h_mem : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) ∈ U := by
      simp [U, proj1]
    have h_zero : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) = 0 := by
      exact (Submodule.mem_bot ℝ).mp (h_bot ▸ h_mem)
    have h_eval := congrFun h_zero 0
    norm_num at h_eval
  · intro h_top
    have h_mem : (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) ∈ U := by
      exact h_top ▸ Submodule.mem_top
    simp [U, proj1] at h_mem
  · rintro ⟨T, hT⟩
    have h_zero : T (0 : Fin 2 → ℝ) = (1 : ℝ) := hT ⟨0, U.zero_mem⟩
    rw [map_zero] at h_zero
    norm_num at h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V W : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    [AddCommGroup W]
    [Module F W]
    (U : Submodule F V)
    (S : U →ₗ[F] W) : True := by
  have _ := (U, S)
  fail_if_success
    (have _ : ¬ (∃ T : V →ₗ[F] W, ∀ u : U, T u = S u) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ T : V →ₗ[F] W, ∀ u : U, T u = S u) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks.extension_of_linear_maps_from_subspaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extension_of_linear_maps_from_subspaces_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks
