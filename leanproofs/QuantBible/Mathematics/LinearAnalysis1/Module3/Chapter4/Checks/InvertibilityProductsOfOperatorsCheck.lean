import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.InvertibilityProductsOfOperators
import Mathlib.Tactic.Linarith

/-!
# Audit File: InvertibilityProductsOfOperators
# Markdown Proof: [[Proof of Invertibility of Products of Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that finite-dimensionality is essential in Proposition 1: on the infinite-dimensional
space `ℕ → ℝ`, the left shift `S` and right shift `T` satisfy `S.comp T = id` (which is invertible)
yet `S` is not injective and therefore not invertible.
-/
lemma invertibility_product_infinite_dim_counterexample :
    ∃ (S T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)),
      (∃ R : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ),
        R.comp (S.comp T) = LinearMap.id ∧ (S.comp T).comp R = LinearMap.id) ∧
      ¬ (∃ S_inv : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ),
        S_inv.comp S = LinearMap.id ∧ S.comp S_inv = LinearMap.id) := by
  let S : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n => f (n + 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n =>
        match n with
        | 0 => 0
        | k + 1 => f k
      map_add' := fun f g => by
        funext n
        cases n with
        | zero => simp
        | succ k => rfl
      map_smul' := fun c f => by
        funext n
        cases n with
        | zero => simp
        | succ k => rfl }
  have h_st : S.comp T = LinearMap.id := by
    ext f n
    rfl
  refine ⟨S, T, ⟨LinearMap.id, ?_, ?_⟩, ?_⟩
  · rw [h_st]; rfl
  · rw [h_st]; rfl
  · rintro ⟨S_inv, h_left, _⟩
    let e0 : ℕ → ℝ := fun n => if n = 0 then 1 else 0
    have h_se0 : S e0 = 0 := by
      funext n
      show e0 (n + 1) = 0
      simp [e0]
    have h_eq : e0 = 0 := by
      calc
        e0 = (S_inv.comp S) e0 := by rw [h_left]; rfl
        _ = S_inv (S e0) := rfl
        _ = S_inv 0 := by rw [h_se0]
        _ = 0 := S_inv.map_zero
    have h_one_eq_zero : (1 : ℝ) = 0 := by
      have := congr_fun h_eq 0
      simpa [e0] using this
    norm_num at h_one_eq_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S T : V →ₗ[F] V) : True := by
  have _ := (S, T)
  fail_if_success
    (have _ :
      ¬ ((∃ R : V →ₗ[F] V, R.comp (S.comp T) = LinearMap.id ∧ (S.comp T).comp R = LinearMap.id) ↔
          (∃ S_inv : V →ₗ[F] V, S_inv.comp S = LinearMap.id ∧ S.comp S_inv = LinearMap.id) ∧
          (∃ T_inv : V →ₗ[F] V, T_inv.comp T = LinearMap.id ∧ T.comp T_inv = LinearMap.id)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.invertibility_product_infinite_dim_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertibility_product_infinite_dim_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
