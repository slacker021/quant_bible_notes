import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.FundamentalTheoremOfLinearMaps

/-!
# Audit File for:
  QuantBible.LinearAnalysis1.Module3.Chapter2.FundamentalTheoremOfLinearMaps
# Markdown Proof: [[Proof of the Fundamental Theorem of Linear Maps]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the finite-dimensionality assumption on `V` and exhibits the linear map
-- `T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)` zeroing every coordinate except index `0`? Wait:
-- `T (f) = fun n => if n = 0 then f 0 else 0` would have infinite-dim kernel.
-- Here we use `T (f) = fun n => if n = 0 then 0 else f n`, whose kernel is the
-- 1-dimensional line spanned by `e₀`, while `Module.finrank ℝ (ℕ → ℝ) = 0`.
/--
Demonstrates that removing `[FiniteDimensional F V]` invalidates the
`Module.finrank` formulation of the Fundamental Theorem of Linear Maps, because
`Module.finrank` returns `0` on infinite-dimensional spaces while the kernel of
a coordinate-zeroing linear map on `ℕ → ℝ` is one-dimensional.
-/
lemma finrank_sensitivity_counterexample :
    ∃ (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)),
      Module.finrank ℝ (ℕ → ℝ) ≠
        Module.finrank ℝ (LinearMap.ker T) + Module.finrank ℝ (LinearMap.range T) := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n => if n = 0 then 0 else f n
      map_add' := fun f g => by
        ext n
        by_cases h : n = 0 <;> simp [h]
      map_smul' := fun c f => by
        ext n
        by_cases h : n = 0 <;> simp [h] }
  refine ⟨T, ?_⟩
  have h_not_fd : ¬ FiniteDimensional ℝ (ℕ → ℝ) := by
    intro h_fd
    let n : ℕ := Module.finrank ℝ (ℕ → ℝ) + 1
    let eval : (ℕ → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun f i => f i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h_surj : Function.Surjective eval := by
      intro g
      refine ⟨fun k => if h : k < n then g ⟨k, h⟩ else 0, ?_⟩
      ext i
      simp [eval, i.isLt]
    have h_le : Module.finrank ℝ (Fin n → ℝ) ≤ Module.finrank ℝ (ℕ → ℝ) :=
      LinearMap.finrank_le_finrank_of_surjective h_surj
    rw [Module.finrank_fin_fun ℝ] at h_le
    omega
  have h_dom_zero : Module.finrank ℝ (ℕ → ℝ) = 0 := by
    exact Module.finrank_of_infinite_dimensional h_not_fd
  have h_ker_one : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    let e : LinearMap.ker T ≃ₗ[ℝ] ℝ :=
      { toFun := fun f => f.val 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun c =>
          ⟨fun n => if n = 0 then c else 0, by
            ext n
            by_cases h : n = 0 <;> simp [T, h]⟩
        left_inv := fun f => by
          apply Subtype.ext
          ext n
          by_cases h : n = 0
          · subst h; simp
          · have hf := congrFun (LinearMap.mem_ker.mp f.property) n
            simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, h, ↓reduceIte] at hf
            simp [h, hf]
        right_inv := fun c => by simp }
    calc
      Module.finrank ℝ (LinearMap.ker T) = Module.finrank ℝ ℝ := e.finrank_eq
      _ = 1 := Module.finrank_self ℝ
  rw [h_dom_zero, h_ker_one]
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) : True := by
  have _ := T
  fail_if_success
    (have _ :
      Module.finrank F V ≠
        Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.range T) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.finrank_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
