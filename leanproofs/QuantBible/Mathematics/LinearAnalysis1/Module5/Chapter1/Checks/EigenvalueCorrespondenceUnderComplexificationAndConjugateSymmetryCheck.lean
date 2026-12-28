import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.EigenvalueCorrespondenceUnderComplexificationAndConjugateSymmetry

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.EigenvalueCorrespondenceUnderComplexificationAndConjugateSymmetry
# Markdown Proof:
  [[Proof of Eigenvalue Correspondence under Complexification and Conjugate Symmetry]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that omitting the real-scalar restriction (allowing non-real `lam : ℂ`) breaks
-- the correspondence with real eigenvalues of `T`: the 90-degree rotation on `ℝ × ℝ` has `i`
-- as a complex eigenvalue of `T_ℂ`, yet has no real eigenvalue.
/--
Demonstrates that a real-linear operator `T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ` can possess a non-real
complex eigenvalue `i` in its complexification while possessing no real eigenvalues at all.
-/
lemma nonreal_eigenvalue_not_real_counterexample :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      (∃ z : (ℝ × ℝ) × (ℝ × ℝ),
        z ≠ (0, 0) ∧ complexifyMap T z = complexifySmul Complex.I z) ∧
      (∀ lam : ℝ, ¬ ∃ u : ℝ × ℝ, u ≠ 0 ∧ T u = lam • u) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (-x.2, x.1)
      map_add' := fun x y => by
        ext <;> simp <;> ring
      map_smul' := fun c x => by
        ext <;> simp <;> ring }
  refine ⟨T, ?_, ?_⟩
  · refine ⟨((1, 0), (0, -1)), ?_, ?_⟩
    · intro h
      have h1 : (1 : ℝ) = 0 := congrArg (fun p => p.1.1) h
      norm_num at h1
    · ext <;> simp [complexifyMap, complexifySmul, T]
  · intro lam h_eig
    rcases h_eig with ⟨⟨x, y⟩, h_ne, h_eq⟩
    have h1 : -y = lam * x := by simpa [T] using congrArg Prod.fst h_eq
    have h2 : x = lam * y := by simpa [T] using congrArg Prod.snd h_eq
    have h_sq : (lam ^ 2 + 1) * y = 0 := by
      have h_sub : -y = lam * (lam * y) := by rw [h1, h2]
      linarith
    have h_pos : lam ^ 2 + 1 > 0 := by nlinarith
    have hy : y = 0 := (mul_eq_zero.mp h_sq).resolve_left (ne_of_gt h_pos)
    have hx : x = 0 := by rw [h2, hy, mul_zero]
    exact h_ne (Prod.ext hx hy)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V)
    (lam : ℝ) : True := by
  have _ := (T, lam)
  fail_if_success
    (have _ : ¬ ((∃ u : V, u ≠ 0 ∧ T u = lam • u) ↔
        (∃ z : V × V, z ≠ (0, 0) ∧ complexifyMap T z = complexifySmul (lam : ℂ) z)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.nonreal_eigenvalue_not_real_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonreal_eigenvalue_not_real_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
