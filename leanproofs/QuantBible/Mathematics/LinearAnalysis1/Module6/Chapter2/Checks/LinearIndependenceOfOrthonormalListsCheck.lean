import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.LinearIndependenceOfOrthonormalLists

/-!
# Audit File: Linear Independence of Orthonormal Lists
# Target Module: QuantBible.LinearAnalysis1.Module6.Chapter2.LinearIndependenceOfOrthonormalLists
# Purpose: Hypothesis-sensitivity counterexample and poison-pill smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter2.Checks

/--
Demonstrates that dropping the orthonormality hypothesis yields a unit-norm list in
`EuclideanSpace ℝ (Fin 2)` that fails to be linearly independent.
-/
theorem counterexample_without_orthonormal :
    ∃ (e : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖e i‖ = 1) ∧ ¬ LinearIndependent ℝ e := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ => b 0
  refine ⟨e, ?_, ?_⟩
  · intro i
    exact b.orthonormal.1 0
  · intro h_li
    have h_zero : (1 : ℝ) = 0 := by
      have h_sum : ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else (-1 : ℝ)) • e i = 0 := by
        simp [Fin.sum_univ_two, e]
      have h_all_zero := Fintype.linearIndependent_iff.mp h_li
        (fun i => if i = 0 then (1 : ℝ) else (-1 : ℝ)) h_sum 0
      simpa using h_all_zero
    norm_num at h_zero

/--
Smoke test verifying that automated solvers cannot derive the negation of
`linear_independence_of_orthonormal_list` from its premises.
-/
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_on : Orthonormal 𝕜 e) :
    LinearIndependent 𝕜 e := by
  fail_if_success
    have : ¬ LinearIndependent 𝕜 e := by
      linarith
  exact linear_independence_of_orthonormal_list e h_on

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter2.Checks.counterexample_without_orthonormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms counterexample_without_orthonormal

end QuantBible.LinearAnalysis1.Module6.Chapter2.Checks
