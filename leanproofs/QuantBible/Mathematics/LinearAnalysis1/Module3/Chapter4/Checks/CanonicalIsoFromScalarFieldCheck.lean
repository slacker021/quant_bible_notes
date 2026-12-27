import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.CanonicalIsoFromScalarField

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4
# Target: Audit and Sensitivity Checks for Canonical Isomorphism from the Scalar Field
# Markdown Proof:
  [[Proof of Canonical Isomorphism between a Vector Space and Linear Maps from the Scalar Field]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

/--
Sensitivity counterexample: evaluating a linear map `T : ℝ →ₗ[ℝ] (Fin 2 → ℝ)` at `0` instead
of `1` does not invert `canonicalPsi`, because it maps every vector to `0`.
-/
theorem eval_at_zero_not_left_inverse :
    ∃ (v : Fin 2 → ℝ), (canonicalPsi (F := ℝ) v) 0 ≠ v := by
  let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨v, ?_⟩
  intro h
  have h0 := congrFun h 0
  dsimp [canonicalPsi, v] at h0
  norm_num at h0

/--
Lightweight poison-pill smoke test verifying that standard automation cannot refute the
canonical inverse identity.
-/
example (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V] (v : V) :
    canonicalPhi (canonicalPsi (F := F) v) = v := by
  fail_if_success
    exfalso
    contradiction
  exact canonical_phi_comp_psi v

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.eval_at_zero_not_left_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_at_zero_not_left_inverse

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
