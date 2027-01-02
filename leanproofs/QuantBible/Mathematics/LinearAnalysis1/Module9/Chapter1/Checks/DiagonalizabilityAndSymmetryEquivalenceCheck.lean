import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.DiagonalizabilityAndSymmetryEquivalence
import Mathlib.Algebra.Field.ZMod

/-!
# Audit File for: DiagonalizabilityAndSymmetryEquivalence
# Markdown Proof:
  [[Proof of Diagonalizability and Symmetry Equivalence for Bilinear Forms]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter1.Checks

open QuantBible.LinearAnalysis1.Module9.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the characteristic guard `(2 : F) ≠ 0` by working over `ZMod 2`.
/--
Demonstrates that removing the hypothesis `(2 : F) ≠ 0` causes diagonalizability
of symmetric bilinear forms to fail: over `ZMod 2` on `Fin 2 → ZMod 2`, the nonzero
symmetric bilinear form `ρ u w = u 0 * w 1 + u 1 * w 0` satisfies `ρ v v = 0` for
every `v`, so its matrix in any basis has zero diagonal and therefore cannot be
diagonal (since it is nonzero).
-/
lemma symm_bilin_not_diag_char_two :
    ∃ ρ : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2),
      (∀ u w, ρ u w = ρ w u) ∧
      ¬ ∃ b : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2),
        ∀ i j, i ≠ j → LinearMap.BilinForm.toMatrix b ρ i j = 0 := by
  let ρ : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (fun u w => u 0 * w 1 + u 1 * w 0)
      (by intro u₁ u₂ w; simp; ring)
      (by intro c u w; simp; ring)
      (by intro u w₁ w₂; simp; ring)
      (by intro c u w; simp; ring)
  have h_sym : ∀ u w : Fin 2 → ZMod 2, ρ u w = ρ w u := by
    intro u w
    change u 0 * w 1 + u 1 * w 0 = w 0 * u 1 + w 1 * u 0
    ring
  have h_alt : ∀ v : Fin 2 → ZMod 2, ρ v v = 0 := by
    intro v
    change v 0 * v 1 + v 1 * v 0 = 0
    calc
      v 0 * v 1 + v 1 * v 0 = (2 : ZMod 2) * (v 0 * v 1) := by ring
      _ = 0 := by
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul]
  have h_ne : ρ ≠ 0 := by
    intro h
    have h_eval : ρ (Pi.single 0 1) (Pi.single 1 1) = 0 := by rw [h]; simp
    have h_one : ρ (Pi.single 0 1) (Pi.single 1 1) = 1 := by
      change (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) 0 *
          (Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 1 +
          (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) 1 *
          (Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 0 = 1
      simp
    rw [h_one] at h_eval
    exact one_ne_zero h_eval
  refine ⟨ρ, h_sym, ?_⟩
  rintro ⟨b, hb⟩
  apply h_ne
  apply (LinearMap.BilinForm.toMatrix b).injective
  rw [map_zero]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [LinearMap.BilinForm.toMatrix_apply, h_alt (b i)]
  · simpa using hb i j hij

-- Audit 2: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.Checks.symm_bilin_not_diag_char_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symm_bilin_not_diag_char_two

end QuantBible.LinearAnalysis1.Module9.Chapter1.Checks
