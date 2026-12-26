import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.ExtendToBasis

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.ExtendToBasis
# Markdown Proof: [[Proof that Every Linearly Independent List Extends to a Basis]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the linear independence hypothesis `h_lin` and exhibits a concrete list
-- in `ℝ²` that cannot be extended to any linearly independent list (hence no basis).
/--
Demonstrates that removing linear independence admits a concrete list in `ℝ²`
containing the zero vector, which admits no linearly independent extension.
-/
lemma extend_to_basis_sensitivity_counterexample :
    ∃ (u : List (Fin 2 → ℝ)),
      ¬ LinearIndependent ℝ (fun i : Fin u.length => u.get i) ∧
      ¬ ∃ b : List (Fin 2 → ℝ),
          u <+: b ∧
          LinearIndependent ℝ (fun i : Fin b.length => b.get i) ∧
          Submodule.span ℝ {v | v ∈ b} = ⊤ := by
  let u : List (Fin 2 → ℝ) := [0]
  have h_not_li : ∀ (b : List (Fin 2 → ℝ)), u <+: b →
      ¬ LinearIndependent ℝ (fun i : Fin b.length => b.get i) := by
    intro b h_pref h_li
    have h_pos : 0 < b.length := by
      have h_le : 1 ≤ b.length := by simpa [u] using h_pref.length_le
      omega
    have h_zero : b.get ⟨0, h_pos⟩ = 0 := by
      rcases h_pref with ⟨t, ht⟩
      have h_eq : b.get ⟨0, h_pos⟩ = (u ++ t).get ⟨0, by rwa [ht]⟩ := by
        simp [ht]
      rw [h_eq]
      simp [u, List.get_eq_getElem]
    have h_ne : b.get ⟨0, h_pos⟩ ≠ 0 := h_li.ne_zero ⟨0, h_pos⟩
    exact h_ne h_zero
  refine ⟨u, h_not_li u (List.prefix_refl u), ?_⟩
  rintro ⟨b, h_pref, h_li, _⟩
  exact h_not_li b h_pref h_li

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 V : Type*}
    [RCLike 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [Module.Finite 𝔽 V]
    (u : List V)
    (h_lin : LinearIndependent 𝔽 (fun i : Fin u.length => u.get i)) : True := by
  have _ := h_lin
  fail_if_success
    (have _ : ¬ ∃ b : List V,
        u <+: b ∧
        LinearIndependent 𝔽 (fun i : Fin b.length => b.get i) ∧
        Submodule.span 𝔽 {v | v ∈ b} = ⊤ := by aesop)
  fail_if_success
    (have _ : ¬ ∃ b : List V,
        u <+: b ∧
        LinearIndependent 𝔽 (fun i : Fin b.length => b.get i) ∧
        Submodule.span 𝔽 {v | v ∈ b} = ⊤ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks.extend_to_basis_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extend_to_basis_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks
