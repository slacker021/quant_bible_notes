import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.GraphCharacterizationLinearMaps

/-!
# Audit File for: Module3.Chapter5.GraphCharacterizationLinearMaps
# Markdown Proof: [[Proof of Graph Characterization of Linear Maps]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that a non-linear function $T : \mathbb{Q} \to \mathbb{Q}$ given by $T(x) = x + 1$
fails to have a graph that is a subspace of $\mathbb{Q} \times \mathbb{Q}$, since $(0, 0)$ does not
lie in the graph.
-/
lemma graph_characterization_sensitivity_counterexample :
    ∃ (T : ℚ → ℚ),
      (¬ ∃ L : ℚ →ₗ[ℚ] ℚ, ∀ v : ℚ, L v = T v) ∧
      (¬ ∃ S : Submodule ℚ (ℚ × ℚ),
        (S : Set (ℚ × ℚ)) = {p : ℚ × ℚ | ∃ v : ℚ, p = (v, T v)}) := by
  let T : ℚ → ℚ := fun x => x + 1
  have h_not_lin : ¬ ∃ L : ℚ →ₗ[ℚ] ℚ, ∀ v : ℚ, L v = T v := by
    rintro ⟨L, hL⟩
    have h0 : L 0 = 1 := by
      calc
        L 0 = T 0 := hL 0
        _ = 1 := by norm_num [T]
    have h_zero : (0 : ℚ) = 1 := by
      calc
        (0 : ℚ) = L 0 := L.map_zero.symm
        _ = 1 := h0
    norm_num at h_zero
  have h_not_sub : ¬ ∃ S : Submodule ℚ (ℚ × ℚ),
      (S : Set (ℚ × ℚ)) = {p : ℚ × ℚ | ∃ v : ℚ, p = (v, T v)} := by
    intro h_sub
    exact h_not_lin ((graph_characterization_linear_maps (F := ℚ) T).mpr h_sub)
  exact ⟨T, h_not_lin, h_not_sub⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V W : Type*}
    [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    (T : V → W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ((∃ L : V →ₗ[F] W, ∀ v : V, L v = T v) ↔
      ∃ S : Submodule F (V × W),
        (S : Set (V × W)) = {p : V × W | ∃ v : V, p = (v, T v)}) := by aesop)
  fail_if_success
    (have _ : ¬ ((∃ L : V →ₗ[F] W, ∀ v : V, L v = T v) ↔
      ∃ S : Submodule F (V × W),
        (S : Set (V × W)) = {p : V × W | ∃ v : V, p = (v, T v)}) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks.graph_characterization_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graph_characterization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks
