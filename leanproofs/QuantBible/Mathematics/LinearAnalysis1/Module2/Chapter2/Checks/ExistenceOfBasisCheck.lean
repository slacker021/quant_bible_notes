import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.ExistenceOfBasis

/-!
# Audit File: ExistenceOfBasis
# Markdown Proof: [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the spanning requirement `Submodule.span 𝔽 (Set.range v) = ⊤` and exhibits
-- a concrete list in `ℝ²` from which no basis of `ℝ²` can be extracted.
/--
Demonstrates that without the spanning hypothesis on a finite list `v`,
no sublist of `v` can span `ℝ²`: the single vector `(1, 0)` does not span `ℝ²`.
-/
lemma existence_of_basis_sensitivity_counterexample :
    ∃ (v : Fin 1 → (Fin 2 → ℝ)),
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) ≠ ⊤ := by
  let e0 : Fin 2 → ℝ := fun i => if i = 0 then (1 : ℝ) else 0
  let v : Fin 1 → (Fin 2 → ℝ) := fun _ => e0
  refine ⟨v, ?_, ?_⟩
  · -- A single nonzero vector is linearly independent.
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 * e0 0 = 0 := by
      have := congrFun hg 0
      simpa [v] using this
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simpa [e0] using h0
  · -- The vector `(0, 1)` does not lie in `span { (1, 0) }`.
    intro h_top
    let e1 : Fin 2 → ℝ := fun i => if i = 1 then (1 : ℝ) else 0
    have h_mem : e1 ∈ Submodule.span ℝ (Set.range v) := by
      rw [h_top]
      trivial
    have h_range : Set.range v = {e0} := by
      ext u
      simp [v]
    rw [h_range, Submodule.mem_span_singleton] at h_mem
    rcases h_mem with ⟨c, hc⟩
    have h1 : c * e0 1 = e1 1 := congrFun hc 1
    simp [e0, e1] at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V]
    [Module.Finite 𝔽 V] : True := by
  fail_if_success
    (have _ : ¬ (∃ (k : ℕ) (B : Fin k → V),
        LinearIndependent 𝔽 B ∧ Submodule.span 𝔽 (Set.range B) = ⊤) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ (k : ℕ) (B : Fin k → V),
        LinearIndependent 𝔽 B ∧ Submodule.span 𝔽 (Set.range B) = ⊤) := by omega)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks.existence_of_basis_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_basis_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks
