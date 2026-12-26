import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.ElementaryLinearIndependence

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces - Chapter 1
# Target: Audit and Counterexamples for ElementaryLinearIndependence
# Primary File: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.ElementaryLinearIndependence
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks

/--
Hypothesis-sensitivity counterexample for Proposition 4: dropping the nonzero-scalar
premise `∀ i, lam i ≠ 0` allows scaling a linearly independent list by `0`, yielding
a linearly dependent list.
-/
theorem proposition_4_sensitivity_zero_scalar :
    let v : Fin 1 → (Fin 1 → ℝ) := ![![1]]
    let lam : Fin 1 → ℝ := ![0]
    LinearIndependent ℝ v ∧ ¬ LinearIndependent ℝ (fun i => lam i • v i) := by
  refine ⟨?_, ?_⟩
  · exact (proposition_2_singleton_iff_ne_zero (𝔽 := ℝ) (![1] : Fin 1 → ℝ)).mpr (by
      intro h
      have h0 := congrFun h 0
      norm_num at h0)
  · intro h_li
    exact (proposition_3_mem_zero_not_linear_independent (𝔽 := ℝ)
      (fun i => (![0] : Fin 1 → ℝ) i • (![![1]] : Fin 1 → (Fin 1 → ℝ)) i)
      ⟨0, by simp⟩) h_li

/--
Hypothesis-sensitivity counterexample for Proposition 5: appending a vector that
already belongs to the span produces a linearly dependent list.
-/
theorem proposition_5_sensitivity_mem_span :
    let v : Fin 1 → (Fin 1 → ℝ) := ![![1]]
    let w : Fin 1 → ℝ := ![2]
    LinearIndependent ℝ v ∧
      w ∈ Submodule.span ℝ (Set.range v) ∧
      ¬ LinearIndependent ℝ (Fin.snoc v w) := by
  have h_li : LinearIndependent ℝ (![![1]] : Fin 1 → (Fin 1 → ℝ)) :=
    (proposition_2_singleton_iff_ne_zero (𝔽 := ℝ) (![1] : Fin 1 → ℝ)).mpr (by
      intro h
      have h0 := congrFun h 0
      norm_num at h0)
  have h_mem :
      (![2] : Fin 1 → ℝ) ∈ Submodule.span ℝ (Set.range (![![1]] : Fin 1 → (Fin 1 → ℝ))) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![2], ?_⟩
    funext i
    fin_cases i
    simp
  refine ⟨h_li, h_mem, ?_⟩
  intro h_ext
  exact ((proposition_5_extend_iff_not_mem_span (𝔽 := ℝ)
    (![![1]] : Fin 1 → (Fin 1 → ℝ)) (![2] : Fin 1 → ℝ) h_li).mp h_ext) h_mem

/--
Poison-pill smoke test verifying that elementary linear algebra premises do not
trivially derive the negation of Proposition 1 via standard automated tactics.
-/
example (_v : Fin 2 → (Fin 2 → ℝ)) : True := by
  fail_if_success
    have : ¬ (LinearIndependent ℝ _v ↔
      ∀ x ∈ Submodule.span ℝ (Set.range _v),
        ∃! a : Fin 2 → ℝ, ∑ i : Fin 2, a i • _v i = x) := by
      linarith
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks.proposition_4_sensitivity_zero_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_4_sensitivity_zero_scalar

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks.proposition_5_sensitivity_mem_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_5_sensitivity_mem_span

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks
