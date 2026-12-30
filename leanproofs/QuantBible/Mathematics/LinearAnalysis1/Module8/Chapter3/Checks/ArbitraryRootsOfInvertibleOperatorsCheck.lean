import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.ArbitraryRootsOfInvertibleOperators
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.DimensionBoundOnNilpotencyIndex

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.ArbitraryRootsOfInvertibleOperators
# Markdown Proof: [[Proof of Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the invertibility premise `h_inv` and exhibits the nilpotent shift operator
-- `T(z₁, z₂) = (z₂, 0)` on `ℂ²`, which has no square root (`k = 2`).
/--
Demonstrates that removing the invertibility hypothesis admits a concrete linear operator
on `ℂ²` with no square root in `Module.End ℂ (Fin 2 → ℂ)`.
-/
lemma exists_invertible_pow_eq_sensitivity_counterexample :
    ∃ (T : Module.End ℂ (Fin 2 → ℂ)) (k : ℕ),
      0 < k ∧
      ¬ IsUnit T ∧
      ¬ ∃ S : Module.End ℂ (Fin 2 → ℂ), S ^ k = T := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![v 1, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have h_not_unit : ¬ IsUnit T := by
    intro h
    have h_inj : Function.Injective T := (Module.End.isUnit_iff T).mp h |>.1
    have h_eq : T ![1, 0] = T ![0, 0] := by
      ext i; fin_cases i <;> simp [T]
    have := congr_fun (h_inj h_eq) 0
    norm_num at this
  have h_no_sqrt : ¬ ∃ S : Module.End ℂ (Fin 2 → ℂ), S ^ 2 = T := by
    rintro ⟨S, hS⟩
    have hT_sq : T ^ 2 = 0 := by
      ext v i; fin_cases i <;> simp [pow_succ, T]
    have hS4 : S ^ 4 = 0 := by
      calc
        S ^ 4 = (S ^ 2) ^ 2 := by rw [← pow_mul]
        _ = T ^ 2 := by rw [hS]
        _ = 0 := hT_sq
    have h_nil : IsNilpotent S := ⟨4, hS4⟩
    have h_finrank : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
    have hS2 : S ^ 2 = 0 := by
      have := QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.nilpotent_pow_finrank_eq_zero S h_nil
      rwa [h_finrank] at this
    rw [hS2] at hS
    have := congr_fun (congr_arg (fun f : Module.End ℂ (Fin 2 → ℂ) => f ![0, 1]) hS.symm) 0
    norm_num [T] at this
  exact ⟨T, 2, by norm_num, h_not_unit, h_no_sqrt⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    (k : ℕ)
    (h_inv : IsUnit T)
    (h_kpos : 0 < k) : True := by
  have _ := T
  have _ := k
  have _ := h_inv
  have _ := h_kpos
  fail_if_success
    (have _ : ¬ ∃ S : Module.End ℂ V, IsUnit S ∧ S ^ k = T := by aesop)
  fail_if_success
    (have _ : ¬ ∃ S : Module.End ℂ V, IsUnit S ∧ S ^ k = T := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks.exists_invertible_pow_eq_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_invertible_pow_eq_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks
