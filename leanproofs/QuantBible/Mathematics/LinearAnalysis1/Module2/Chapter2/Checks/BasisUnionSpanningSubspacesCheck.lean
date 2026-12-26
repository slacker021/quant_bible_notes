import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.BasisUnionSpanningSubspaces

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.BasisUnionSpanningSubspaces
# Markdown Proof:
  [[Proof of Existence of a Basis within the Union of Spanning Subspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_sup : U ⊔ W = ⊤` and exhibits proper subspaces `U = W = span {(1, 0)}` of `ℝ²`
-- whose sum is strictly smaller than `ℝ²`, so no basis of `ℝ²` can lie in `U ∪ W`.
/--
Demonstrates that dropping the spanning hypothesis `U ⊔ W = ⊤` allows a concrete
pair of subspaces in `ℝ²` such that no basis of `ℝ²` has all vectors in `U ∪ W`.
-/
lemma basis_union_spanning_subspaces_sensitivity_counterexample :
    ∃ (U W : Submodule ℝ (Fin 2 → ℝ)),
      U ⊔ W ≠ ⊤ ∧
      ¬ ∃ (k : ℕ) (b : Module.Basis (Fin k) ℝ (Fin 2 → ℝ)),
        ∀ i : Fin k, b i ∈ (U : Set (Fin 2 → ℝ)) ∪ (W : Set (Fin 2 → ℝ)) := by
  let u₀ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
  let U : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {u₀}
  refine ⟨U, U, ?_, ?_⟩
  · intro h_sup
    have he_mem : e₁ ∈ U ⊔ U := by rw [h_sup]; trivial
    rw [sup_idem] at he_mem
    rcases Submodule.mem_span_singleton.mp he_mem with ⟨c, hc⟩
    have h1 : (c • u₀) 1 = e₁ 1 := congrFun hc 1
    simp [u₀, e₁] at h1
  · rintro ⟨k, b, hb⟩
    have he_repr : e₁ = ∑ i : Fin k, (b.repr e₁ i) • b i := (b.sum_repr e₁).symm
    have he_in_U : e₁ ∈ U := by
      rw [he_repr]
      refine Submodule.sum_mem U ?_
      intro i _
      have hi_mem : b i ∈ U := by
        rcases hb i with hU | hU <;> exact hU
      exact Submodule.smul_mem U _ hi_mem
    rcases Submodule.mem_span_singleton.mp he_in_U with ⟨c, hc⟩
    have h1 : (c • u₀) 1 = e₁ 1 := congrFun hc 1
    simp [u₀, e₁] at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `U ⊔ W ≠ ⊤`.
example
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]
    (U W : Submodule 𝕜 V)
    (h_sup : U ⊔ W = ⊤) : True := by
  have _ := U
  have _ := W
  have _ := h_sup
  fail_if_success
    (have _ : U ⊔ W ≠ ⊤ := by aesop)
  fail_if_success
    (have _ : U ⊔ W ≠ ⊤ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks.basis_union_spanning_subspaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_union_spanning_subspaces_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks
