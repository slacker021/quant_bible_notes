import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.FirstIsomorphismTheorem

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.FirstIsomorphismTheorem
# Markdown Proof: [[Proof of the First Isomorphism Theorem for Vector Spaces]]
# Purpose: Boundary-case verification and smoke test for the First Isomorphism Theorem.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Boundary-case verification (zero map T = 0 has ker T = ⊤ and range T_tilde = ⊥)
/--
Verifies that for the zero linear map `T = 0 : V →ₗ[F] W`, the induced map `T_tilde` satisfies
`range T_tilde = ⊥` and is still injective on `V ⧸ ker T`.
-/
lemma first_isomorphism_zero_map_check
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W] :
    let T : V →ₗ[F] W := 0
    let T_tilde : (V ⧸ LinearMap.ker T) →ₗ[F] W := (LinearMap.ker T).liftQ T le_rfl
    Function.Injective T_tilde ∧ LinearMap.range T_tilde = ⊥ := by
  intro T T_tilde
  have h := first_isomorphism_theorem T
  refine ⟨h.2.2.2.1, ?_⟩
  rw [h.2.2.2.2.1]
  exact LinearMap.range_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (LinearMap.range ((LinearMap.ker T).liftQ T le_rfl) = LinearMap.range T) := by
      aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.ker ((LinearMap.ker T).liftQ T le_rfl) = ⊥) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the boundary check
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.Checks.first_isomorphism_zero_map_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_isomorphism_zero_map_check

end QuantBible.LinearAnalysis1.Module3.Chapter5.Checks
