import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.SpanningListContainsBasis
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.SpanningListContainsBasis
# Markdown Proof: [[Proof that Every Spanning List Contains a Basis]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the spanning premise `h_span` and exhibits a concrete list in `ℝ²`
-- whose sublists cannot span `ℝ²`.
/--
Demonstrates that removing the spanning hypothesis permits a non-empty list
`![![1, 0]]` in `ℝ²` such that no sublist spans the entire space `⊤`.
-/
lemma spanning_list_contains_basis_sensitivity_counterexample :
    ∃ (n : ℕ) (v : Fin n → (Fin 2 → ℝ)),
      0 < n ∧
      ¬ (∃ (m : ℕ) (ι : Fin m → Fin n),
          StrictMono ι ∧
          LinearIndependent ℝ (v ∘ ι) ∧
          Submodule.span ℝ (Set.range (v ∘ ι)) = ⊤) := by
  let v : Fin 1 → (Fin 2 → ℝ) := ![![1, 0]]
  refine ⟨1, v, by norm_num, ?_⟩
  rintro ⟨m, ι, _, _, h_top⟩
  have h_mem : (![0, 1] : Fin 2 → ℝ) ∈ Submodule.span ℝ (Set.range (v ∘ ι)) := by
    rw [h_top]
    trivial
  have h_sub : Set.range (v ∘ ι) ⊆ Set.range v := by
    rintro u ⟨i, rfl⟩
    exact ⟨ι i, rfl⟩
  have h_mem_v : (![0, 1] : Fin 2 → ℝ) ∈ Submodule.span ℝ (Set.range v) :=
    Submodule.span_mono h_sub h_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at h_mem_v
  rcases h_mem_v with ⟨a, ha⟩
  have h1 : (0 : ℝ) = 1 := by
    simpa [v] using congrFun ha 1
  norm_num at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (n : ℕ)
    (v : Fin n → V)
    (h_span : Submodule.span 𝔽 (Set.range v) = ⊤) : True := by
  have _ := h_span
  fail_if_success
    (have _ : ¬ (∃ (m : ℕ) (ι : Fin m → Fin n),
        StrictMono ι ∧
        LinearIndependent 𝔽 (v ∘ ι) ∧
        Submodule.span 𝔽 (Set.range (v ∘ ι)) = ⊤) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ (m : ℕ) (ι : Fin m → Fin n),
        StrictMono ι ∧
        LinearIndependent 𝔽 (v ∘ ι) ∧
        Submodule.span 𝔽 (Set.range (v ∘ ι)) = ⊤) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks.spanning_list_contains_basis_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spanning_list_contains_basis_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks
