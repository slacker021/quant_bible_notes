import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.InvarianceOfBasisLength

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.InvarianceOfBasisLength
# Markdown Proof: [[Proof of Invariance of Basis Length]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the spanning half of `IsFiniteBasis` on `b₁` (keeping linear independence) and exhibits
-- `b₁ = [(1, 0)]` of length `1` and a basis `b₂ = [(1, 0), (0, 1)]` of length `2` in `ℝ²`,
-- violating `b₁.length = b₂.length`.
/--
Demonstrates that removing the spanning requirement from `b₁` admits a linearly independent
list of length `1` and a basis of length `2` in `ℝ²`, violating `b₁.length = b₂.length`.
-/
lemma invariance_of_basis_length_sensitivity_counterexample :
    ∃ (b₁ b₂ : List (Fin 2 → ℝ)),
      LinearIndependent ℝ (fun i : Fin b₁.length => b₁[i]) ∧
      IsFiniteBasis ℝ b₂ ∧
      ¬ IsFiniteBasis ℝ b₁ ∧
      b₁.length ≠ b₂.length := by
  let e1 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let e2 : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
  let b₁ : List (Fin 2 → ℝ) := [e1]
  let b₂ : List (Fin 2 → ℝ) := [e1, e2]
  have h_li1 : LinearIndependent ℝ (fun i : Fin b₁.length => b₁[i]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congr_fun hg 0
    simpa [b₁, e1] using h0
  have h_b2 : IsFiniteBasis ℝ b₂ := by
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : g 0 = 0 := by
        have := congr_fun hg 0
        simpa [b₂, e1, e2, Fin.sum_univ_two] using this
      have h1 : g 1 = 0 := by
        have := congr_fun hg 1
        simpa [b₂, e1, e2, Fin.sum_univ_two] using this
      fin_cases i <;> assumption
    · apply le_antisymm le_top
      intro x _
      have hx : x = x 0 • e1 + x 1 • e2 := by
        ext i
        fin_cases i <;> simp [e1, e2]
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b₂])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b₂])))
  refine ⟨b₁, b₂, h_li1, h_b2, ?_, by decide⟩
  intro h_b1
  have h_eq : b₁.length = b₂.length :=
    QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.invariance_of_basis_length
      b₁ b₂ h_b1 h_b2
  norm_num [b₁, b₂] at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `b₁.length ≠ b₂.length`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (b₁ b₂ : List V)
    (h_b1 : IsFiniteBasis 𝔽 b₁)
    (h_b2 : IsFiniteBasis 𝔽 b₂) : True := by
  have _ := h_b1
  have _ := h_b2
  fail_if_success
    (have _ : b₁.length ≠ b₂.length := by aesop)
  fail_if_success
    (have _ : b₁.length ≠ b₂.length := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks.invariance_of_basis_length_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariance_of_basis_length_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks
