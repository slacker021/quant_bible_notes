import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.SimplicityOfTheOperatorAlgebra

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter1.SimplicityOfTheOperatorAlgebra
# Markdown Proof: [[Proof of Simplicity of the Operator Algebra]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the right-ideal premise `h_right` and exhibits a proper nonzero left ideal
-- of `End(Fin 2 → ℝ)`, namely all operators vanishing on the first basis vector `e₀`.
/--
Demonstrates that removing the right-ideal closure premise `h_right` admits a concrete
proper nonzero left ideal on `Fin 2 → ℝ`.
-/
lemma simplicity_of_operator_algebra_sensitivity_counterexample :
    ∃ (E : Submodule ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))),
      (∀ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ e ∈ E, T.comp e ∈ E) ∧
      ¬ (E = ⊥ ∨ E = ⊤) := by
  let e₀ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let E : Submodule ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :=
    { carrier := { e | e e₀ = 0 }
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, LinearMap.zero_apply]
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq, LinearMap.smul_apply] at ha ⊢
        rw [ha, smul_zero] }
  refine ⟨E, ?_, ?_⟩
  · intro T e he
    change (T.comp e) e₀ = 0
    change e e₀ = 0 at he
    rw [LinearMap.comp_apply, he, map_zero]
  · intro h_or
    rcases h_or with h_bot | h_top
    · let p : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun v i => if i = 1 then v 1 else 0
          map_add' := by
            intro x y
            ext i
            by_cases hi : i = 1 <;> simp [hi]
          map_smul' := by
            intro c x
            ext i
            by_cases hi : i = 1 <;> simp [hi] }
      have hp_mem : p ∈ E := by
        change p e₀ = 0
        ext i
        by_cases hi : i = 1 <;> simp [p, e₀, hi]
      rw [h_bot, Submodule.mem_bot] at hp_mem
      have h_eval := LinearMap.congr_fun hp_mem (fun _ : Fin 2 => (1 : ℝ))
      have h_coord := congr_fun h_eval 1
      simp [p] at h_coord
    · have hid_mem : (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∈ E := by
        rw [h_top]
        exact Submodule.mem_top
      change (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) e₀ = 0 at hid_mem
      have h_coord := congr_fun hid_mem 0
      simp [e₀] at h_coord

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (E : Submodule F (V →ₗ[F] V))
    (h_left : ∀ T : V →ₗ[F] V, ∀ e ∈ E, T.comp e ∈ E)
    (h_right : ∀ e ∈ E, ∀ T : V →ₗ[F] V, e.comp T ∈ E) : True := by
  have _ := And.intro h_left h_right
  fail_if_success
    (have _ : ¬ (E = ⊥ ∨ E = ⊤) := by aesop)
  fail_if_success
    (have _ : ¬ (E = ⊥ ∨ E = ⊤) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.Checks.simplicity_of_operator_algebra_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simplicity_of_operator_algebra_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter1.Checks
