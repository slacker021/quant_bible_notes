import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.JordanCanonicalFormExistence

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module8.Chapter3.JordanCanonicalFormExistence
# Markdown Proof: [[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that over `ℝ` (dropping algebraic closedness of `ℂ`), a real linear operator
-- on `ℝ²` (a 90-degree rotation) has no real eigenvalues, so no Jordan canonical form over `ℝ`
-- exists.
/--
Demonstrates that replacing `ℂ` with `ℝ` admits a concrete linear operator on `Fin 2 → ℝ`
that has no real eigenvalue.
-/
lemma jordan_canonical_form_existence_sensitivity_counterexample :
    ∃ T : Module.End ℝ (Fin 2 → ℝ), ∀ lam : ℝ, ¬ T.HasEigenvalue lam := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x => ![-x 1, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨T, ?_⟩
  intro lam h_eig
  rw [Module.End.hasEigenvalue_iff] at h_eig
  have h_ex : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ v ∈ T.eigenspace lam := by
    by_contra h
    push Not at h
    apply h_eig
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv_ne
    exact h v hv_ne hv
  obtain ⟨v, hv_ne, hv_mem⟩ := h_ex
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have h0 : -v 1 = lam * v 0 := by simpa [T] using congr_fun hv_mem 0
  have h1 : v 0 = lam * v 1 := by simpa [T] using congr_fun hv_mem 1
  have hsq : (lam ^ 2 + 1) * v 1 = 0 := by
    calc
      (lam ^ 2 + 1) * v 1 = lam * (lam * v 1) + v 1 := by ring
      _ = lam * v 0 + v 1 := by rw [h1]
      _ = -v 1 + v 1 := by rw [← h0]
      _ = 0 := by ring
  have hpos : lam ^ 2 + 1 ≠ 0 := by nlinarith
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos
  have hv0 : v 0 = 0 := by rw [h1, hv1, mul_zero]
  apply hv_ne
  ext i
  fin_cases i <;> simp [hv0, hv1]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (∃ s : Finset ℂ, ∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ s : Finset ℂ, ∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.Checks.jordan_canonical_form_existence_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordan_canonical_form_existence_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module8.Chapter3.Checks
