import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.CayleyHamiltonTheorem

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.CayleyHamiltonTheorem
# Markdown Proof: [[Proof of The Cayley-Hamilton Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that replacing the characteristic polynomial `(X - 1)^2` with the strictly
smaller-degree factor `X - 1` fails to annihilate the shear operator `T(z₁, z₂) = (z₁ + z₂, z₂)`
on `Fin 2 → ℂ`. This confirms that the full multiplicity in `T.charpoly` is necessary.
-/
lemma cayley_hamilton_sensitivity_counterexample :
    ∃ (T : Module.End ℂ (Fin 2 → ℂ)),
      Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 ∧
      Polynomial.aeval T ((Polynomial.X - 1 : Polynomial ℂ) ^ 2) = 0 := by
  let T : Module.End ℂ (Fin 2 → ℂ) := {
    toFun := fun v => ![v 0 + v 1, v 1]
    map_add' := fun u v => by
      ext i
      fin_cases i
      · simp; ring
      · simp
    map_smul' := fun c v => by
      ext i
      fin_cases i
      · simp; ring
      · simp
  }
  refine ⟨T, ?_, ?_⟩
  · intro h_zero
    have h_eval : (Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℂ)) ![0, 1] 0 = 0 := by
      have := congr_arg (fun f : Module.End ℂ (Fin 2 → ℂ) => f ![0, 1] 0) h_zero
      simpa using this
    simp [T] at h_eval
  · ext v i
    have h_sq : Polynomial.aeval T ((Polynomial.X - 1 : Polynomial ℂ) ^ 2) =
        (T - 1) * (T - 1) := by
      simp [sq]
    rw [h_sq]
    fin_cases i
    · fin_cases v <;> simp [T, Matrix.vecHead, Matrix.vecTail]
    · simp [T]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) : True := by
  have _ := T
  fail_if_success
    (have _ : Polynomial.aeval T T.charpoly ≠ 0 := by aesop)
  fail_if_success
    (have _ : Polynomial.aeval T T.charpoly ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.cayley_hamilton_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_hamilton_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
