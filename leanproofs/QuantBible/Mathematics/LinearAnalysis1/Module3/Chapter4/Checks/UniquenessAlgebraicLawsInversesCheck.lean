import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.UniquenessAlgebraicLawsInverses
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith

/-!
# Audit File: UniquenessAlgebraicLawsInverses
# Markdown Proof: [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that uniqueness fails if only left inverses are required: on `ℕ → ℝ`, the right
shift `T` has two distinct left inverses `S₁` and `S₂`.
-/
lemma left_inverse_not_unique_counterexample :
    ∃ (T S₁ S₂ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)),
      S₁.comp T = LinearMap.id ∧
      S₂.comp T = LinearMap.id ∧
      S₁ ≠ S₂ := by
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
  let S₁ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n => f (n + 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S₂ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n =>
        match n with
        | 0 => f 0 + f 1
        | k + 1 => f (k + 2)
      map_add' := fun f g => by
        funext n
        cases n with
        | zero => dsimp; ring
        | succ k => rfl
      map_smul' := fun c f => by
        funext n
        cases n with
        | zero => dsimp; ring
        | succ k => rfl }
  have h1 : S₁.comp T = LinearMap.id := by
    ext f n
    rfl
  have h2 : S₂.comp T = LinearMap.id := by
    ext f n
    cases n with
    | zero =>
      change (0 : ℝ) + f 0 = f 0
      ring
    | succ k => rfl
  have hne : S₁ ≠ S₂ := by
    intro h
    let e0 : ℕ → ℝ := fun n => if n = 0 then 1 else 0
    have hval := congr_fun (congr_arg (fun L => L e0) h) 0
    have h_zero_eq_one : (0 : ℝ) = 1 := by
      simp [S₁, S₂, e0] at hval
    norm_num at h_zero_eq_one
  exact ⟨T, S₁, S₂, h1, h2, hne⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) (S₁ S₂ : W →ₗ[F] V) : True := by
  have _ := (T, S₁, S₂)
  fail_if_success
    (have _ :
      S₁.comp T = LinearMap.id → T.comp S₂ = LinearMap.id → S₁ = S₂ := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.left_inverse_not_unique_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms left_inverse_not_unique_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
