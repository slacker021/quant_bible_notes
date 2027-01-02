import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.PolarizationCharacterizationQuadraticForms
import Mathlib.Algebra.Field.ZMod

/-!
# Audit File for: PolarizationCharacterizationQuadraticForms
# Markdown Proof:
  [[Proof of Polarization Characterization of Quadratic Forms]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter1.Checks

open QuantBible.LinearAnalysis1.Module9.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Over `ZMod 2`, uniqueness in condition (b) fails: the zero quadratic form is represented
-- by both `0` and the nonzero symmetric alternating form `β(u, w) = u 0 * w 1 + u 1 * w 0`.
lemma polarization_char_two_uniqueness_counterexample :
    IsQuadraticFormOfBilin (fun _ : Fin 2 → ZMod 2 => (0 : ZMod 2)) ∧
    ¬ HasUniqueSymBilin (fun _ : Fin 2 → ZMod 2 => (0 : ZMod 2)) := by
  refine ⟨⟨0, by intro v; simp⟩, ?_⟩
  intro ⟨ρ, _, huniq⟩
  let β : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (fun u w => u 0 * w 1 + u 1 * w 0)
      (by intro u₁ u₂ w; simp; ring)
      (by intro c u w; simp; ring)
      (by intro u w₁ w₂; simp; ring)
      (by intro c u w; simp; ring)
  have h0_eq : (0 : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2)) = ρ :=
    huniq 0 ⟨Submodule.zero_mem _, by intro v; simp⟩
  have hβ_sym : β ∈ symBilinSubmodule (ZMod 2) (Fin 2 → ZMod 2) := by
    intro u w
    change u 0 * w 1 + u 1 * w 0 = w 0 * u 1 + w 1 * u 0
    ring
  have hβ_diag : ∀ v : Fin 2 → ZMod 2, (0 : ZMod 2) = β v v := by
    intro v
    change (0 : ZMod 2) = v 0 * v 1 + v 1 * v 0
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      (0 : ZMod 2) = (2 : ZMod 2) * (v 0 * v 1) := by rw [h2, zero_mul]
      _ = v 0 * v 1 + v 1 * v 0 := by ring
  have hβ_eq : β = ρ := huniq β ⟨hβ_sym, hβ_diag⟩
  have hβ_zero : β = 0 := hβ_eq.trans h0_eq.symm
  have h_eval : β (Pi.single 0 1) (Pi.single 1 1) = 0 := by
    rw [hβ_zero]
    simp
  have h_one : β (Pi.single 0 1) (Pi.single 1 1) = 1 := by
    change (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) 0 *
        (Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 1 +
        (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) 1 *
        (Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 0 = 1
    simp
  rw [h_one] at h_eval
  exact one_ne_zero h_eval

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (h_char : (2 : F) ≠ 0) (q : V → F) : True := by
  have _ := h_char
  fail_if_success
    (have _ : ¬ (IsQuadraticFormOfBilin q ↔ HasUniqueSymBilin q) := by aesop)
  fail_if_success
    (have _ : ¬ (IsQuadraticFormOfBilin q ↔ HasUniqueSymBilin q) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.Checks.polarization_char_two_uniqueness_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarization_char_two_uniqueness_counterexample

end QuantBible.LinearAnalysis1.Module9.Chapter1.Checks
