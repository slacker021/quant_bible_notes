module

public import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.ConcatenationBasesDirectSums
public import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module2.Chapter2.ConcatenationBasesDirectSums
# Markdown Proof: [[Proof of Concatenation of Bases for Direct Sums]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter2.Checks

public section

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `IsCompl U W` premise (specifically disjointness `U ⊓ W = ⊥`) and exhibits
-- `U = W = ℝ` with `u = [1]` and `w = [1]`: both bases are valid and `U ⊔ W = ⊤`,
-- yet the concatenated list `[1, 1]` is linearly dependent.
/--
Demonstrates that removing the direct-sum condition `IsCompl U W` in Proposition 1
allows two identical one-dimensional bases of `ℝ` whose concatenation is linearly dependent.
-/
lemma concat_bases_two_direct_sum_sensitivity_counterexample :
    ∃ (U W : Submodule ℝ ℝ) (u : Fin 1 → ℝ) (w : Fin 1 → ℝ),
      U ⊔ W = ⊤ ∧
      LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range u) = U ∧
      LinearIndependent ℝ w ∧
      Submodule.span ℝ (Set.range w) = W ∧
      ¬ LinearIndependent ℝ (Sum.elim u w) := by
  let u : Fin 1 → ℝ := fun _ => 1
  let w : Fin 1 → ℝ := fun _ => 1
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simpa [u] using hc
  have h_span : Submodule.span ℝ (Set.range u) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x • (1 : ℝ) = x := by simp
    rw [← hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  refine ⟨⊤, ⊤, u, w, sup_idem ⊤, hu_li, h_span, hu_li, h_span, ?_⟩
  intro h_li
  have h_zero :
      (∑ x : Fin 1 ⊕ Fin 1,
        (Sum.elim (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-1 : ℝ)) x) •
          Sum.elim u w x) = 0 := by
    simp [Fintype.sum_sum_type, u, w]
  have h_c := (Fintype.linearIndependent_iff.mp h_li)
    (Sum.elim (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-1 : ℝ))) h_zero (Sum.inl 0)
  norm_num at h_c

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V)
    (h_compl : IsCompl U W)
    {m n : ℕ}
    (u : Fin m → V)
    (w : Fin n → V)
    (h_u_li : LinearIndependent F u)
    (h_u_span : Submodule.span F (Set.range u) = U)
    (h_w_li : LinearIndependent F w)
    (h_w_span : Submodule.span F (Set.range w) = W) : True := by
  have _ := And.intro h_compl (And.intro h_u_li (And.intro h_u_span (And.intro h_w_li h_w_span)))
  fail_if_success
    (have _ : ¬ (LinearIndependent F (Sum.elim u w) ∧
        Submodule.span F (Set.range (Sum.elim u w)) = ⊤) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearIndependent F (Sum.elim u w) ∧
        Submodule.span F (Set.range (Sum.elim u w)) = ⊤) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.Checks.concat_bases_two_direct_sum_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concat_bases_two_direct_sum_sensitivity_counterexample

end

end QuantBible.LinearAnalysis1.Module2.Chapter2.Checks
