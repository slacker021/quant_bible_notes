import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.ExistenceComplementarySubspaces

/-!
# Audit File for: ExistenceComplementarySubspaces
# Markdown Proof: [[Proof of Existence of Complementary Subspaces]]
# Purpose: Kernel-checked sanity test and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Explicit Concrete Verification on ℝ²
/--
Verifies that the x-axis and y-axis in `ℝ²` satisfy the complementary subspace
conditions `U ⊔ W = ⊤` and `U ⊓ W = ⊥`.
-/
lemma exists_complementary_subspace_concrete_r2 :
    let U : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 0]}
    let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![0, 1]}
    U ⊔ W = ⊤ ∧ U ⊓ W = ⊥ := by
  intro U W
  constructor
  · apply top_unique
    intro v _
    have h_decomp : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [h_decomp]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem U (v 0) (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.smul_mem W (v 1) (Submodule.subset_span (Set.mem_singleton _)))
  · rw [Submodule.eq_bot_iff]
    intro v hv
    rcases hv with ⟨hU, hW⟩
    change v ∈ Submodule.span ℝ {![1, 0]} at hU
    change v ∈ Submodule.span ℝ {![0, 1]} at hW
    rw [Submodule.mem_span_singleton] at hU hW
    rcases hU with ⟨a, rfl⟩
    rcases hW with ⟨b, hb⟩
    have h0 : b * 0 = a * 1 := congr_fun hb 0
    have ha : a = 0 := by linarith
    simp [ha]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (U : Submodule F V) : True := by
  have _ := U
  fail_if_success
    (have _ : ¬ (∃ W : Submodule F V, U ⊔ W = ⊤ ∧ U ⊓ W = ⊥) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ W : Submodule F V, U ⊔ W = ⊤ ∧ U ⊓ W = ⊥) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Audit Lemma
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks.exists_complementary_subspace_concrete_r2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_complementary_subspace_concrete_r2

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks
