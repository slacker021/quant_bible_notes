import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.CodimensionOneDecomposition

/-!
# Audit File for: ...Chapter2.CodimensionOneDecomposition
# Markdown Proof: [[Proof of Codimension-One Decomposition for Nonzero Linear Functionals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `u ∉ LinearMap.ker φ` and chooses `u = 0` with `φ(x₁, x₂) = x₁`.
/--
Demonstrates that removing `u ∉ LinearMap.ker φ` allows `φ ≠ 0` and `u = 0`
to fail `IsCompl (LinearMap.ker φ) (Submodule.span ℝ {u})`.
-/
lemma codimension_one_decomposition_sensitivity_counterexample :
    ∃ (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (u : Fin 2 → ℝ),
      φ ≠ 0 ∧ ¬ IsCompl (LinearMap.ker φ) (Submodule.span ℝ {u}) := by
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h_nonzero : φ ≠ 0 := by
    intro h_eq
    have h_val := LinearMap.congr_fun h_eq (fun _ => 1)
    norm_num [φ] at h_val
  refine ⟨φ, 0, h_nonzero, ?_⟩
  intro h_compl
  have h_sup : LinearMap.ker φ ⊔ Submodule.span ℝ {(0 : Fin 2 → ℝ)} = ⊤ :=
    codisjoint_iff.mp h_compl.codisjoint
  have h_span_bot : Submodule.span ℝ {(0 : Fin 2 → ℝ)} = ⊥ :=
    Submodule.span_zero_singleton ℝ
  rw [h_span_bot, sup_bot_eq] at h_sup
  have h_mem : (fun _ : Fin 2 => (1 : ℝ)) ∈ LinearMap.ker φ := by
    rw [h_sup]
    trivial
  have h_zero : φ (fun _ => 1) = 0 := LinearMap.mem_ker.mp h_mem
  norm_num [φ] at h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 V : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    (φ : V →ₗ[𝔽] 𝔽)
    (u : V) : True := by
  have _ := φ
  have _ := u
  fail_if_success
    (have _ : ¬ IsCompl (LinearMap.ker φ) (Submodule.span 𝔽 {u}) := by aesop)
  fail_if_success
    (have _ : ¬ IsCompl (LinearMap.ker φ) (Submodule.span 𝔽 {u}) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.codimension_one_decomposition_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms codimension_one_decomposition_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
