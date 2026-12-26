import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.HyperplaneIntersectionRep

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.HyperplaneIntersectionRep
# Markdown Proof: [[Proof of Hyperplane-Intersection Representation of Proper Subspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the proper-subspace hypothesis `U ≠ ⊤` and exhibits `U = ⊤` in `ℝ²`,
-- for which `n - m = 0` and the empty intersection of hyperplanes is `⊤`, while
-- no *non-empty* family of `(n - 1)`-dimensional subspaces can intersect to `⊤`.
/--
Demonstrates that removing the proper-subspace hypothesis `U ≠ ⊤` admits
`U = ⊤` in `ℝ²`, where no non-empty family of `1`-dimensional subspaces
intersects to `U`.
-/
lemma hyperplane_intersection_rep_sensitivity_counterexample :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ)),
      1 ≤ Module.finrank ℝ (Fin 2 → ℝ) ∧
      ¬ (U ≠ ⊤) ∧
      ¬ ∃ (r : ℕ) (H : Fin r → Submodule ℝ (Fin 2 → ℝ)),
          1 ≤ r ∧
          (∀ k, Module.finrank ℝ (H k) = Module.finrank ℝ (Fin 2 → ℝ) - 1) ∧
          U = ⨅ k, H k := by
  refine ⟨⊤, by simp, not_not.mpr rfl, ?_⟩
  rintro ⟨r, H, hr, h_dim, h_eq⟩
  have h_top_le : ⊤ ≤ H ⟨0, hr⟩ := by
    rw [h_eq]
    exact iInf_le H ⟨0, hr⟩
  have h_H0_top : H ⟨0, hr⟩ = ⊤ := top_unique h_top_le
  have h_dim0 := h_dim ⟨0, hr⟩
  rw [h_H0_top, finrank_top] at h_dim0
  simp at h_dim0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 V : Type*}
    [RCLike 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [Module.Finite 𝔽 V]
    (h_dim_pos : 1 ≤ Module.finrank 𝔽 V)
    (U : Submodule 𝔽 V)
    (h_proper : U ≠ ⊤) : True := by
  have _ : 1 ≤ Module.finrank 𝔽 V ∧ U ≠ ⊤ := ⟨h_dim_pos, h_proper⟩
  fail_if_success
    (have _ : ¬ ∃ H : Fin (Module.finrank 𝔽 V - Module.finrank 𝔽 U) → Submodule 𝔽 V,
        (∀ k, Module.finrank 𝔽 (H k) = Module.finrank 𝔽 V - 1) ∧
        U = ⨅ k, H k := by aesop)
  fail_if_success
    (have _ : ¬ ∃ H : Fin (Module.finrank 𝔽 V - Module.finrank 𝔽 U) → Submodule 𝔽 V,
        (∀ k, Module.finrank 𝔽 (H k) = Module.finrank 𝔽 V - 1) ∧
        U = ⨅ k, H k := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks.hyperplane_intersection_rep_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hyperplane_intersection_rep_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks
