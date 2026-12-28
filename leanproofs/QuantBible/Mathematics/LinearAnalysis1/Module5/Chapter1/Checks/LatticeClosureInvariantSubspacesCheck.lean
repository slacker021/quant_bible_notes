import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.LatticeClosureInvariantSubspaces
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module5.Chapter1.LatticeClosureInvariantSubspaces
# Markdown Proof:
  [[Proof of Lattice Closure of Invariant Subspaces under Sums and Arbitrary Intersections.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the invariance premise `h_inv` on a single-subspace family (`m = 1`) over `ℝ²`
-- and exhibits a coordinate-swap operator for which the sum is not `T`-invariant.
/--
Demonstrates that removing the per-subspace `T`-invariance hypothesis admits a concrete
linear operator on `ℝ²` and a single subspace whose sum (itself) is not `T`-invariant.
-/
lemma invariant_subspace_sum_sensitivity_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (V_sub : Fin 1 → Submodule ℝ (Fin 2 → ℝ)),
      ¬ (∀ w ∈ (⨆ k : Fin 1, V_sub k), T w ∈ (⨆ k : Fin 1, V_sub k)) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i =>
        match i with
        | 0 => x 1
        | 1 => x 0
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> rfl
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> rfl }
  let e1 : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
  let V_sub : Fin 1 → Submodule ℝ (Fin 2 → ℝ) := fun _ => Submodule.span ℝ {e1}
  refine ⟨T, V_sub, ?_⟩
  intro h_closed
  have he1_mem : e1 ∈ ⨆ k : Fin 1, V_sub k :=
    Submodule.mem_iSup_of_mem (0 : Fin 1) (Submodule.subset_span rfl)
  have hTe1_mem : T e1 ∈ ⨆ k : Fin 1, V_sub k := h_closed e1 he1_mem
  have hTe1_in_span : T e1 ∈ Submodule.span ℝ {e1} := by
    simpa [V_sub] using hTe1_mem
  rcases Submodule.mem_span_singleton.mp hTe1_in_span with ⟨c, hc⟩
  have h1 : (c • e1) 1 = (T e1) 1 := congrFun hc 1
  norm_num [T, e1] at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (m : ℕ)
    (hm : 0 < m)
    (V_sub : Fin m → Submodule F V)
    (h_inv : ∀ k : Fin m, ∀ v ∈ V_sub k, T v ∈ V_sub k) : True := by
  have _ := T
  have _ := hm
  have _ := V_sub
  have _ := h_inv
  fail_if_success
    (have _ : ¬ (∀ w ∈ (⨆ k : Fin m, V_sub k), T w ∈ (⨆ k : Fin m, V_sub k)) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ w ∈ (⨆ k : Fin m, V_sub k), T w ∈ (⨆ k : Fin m, V_sub k)) := by linarith)
  trivial

example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {A : Type*}
    (h_ne : Nonempty A)
    (T : V →ₗ[F] V)
    (U_sub : A → Submodule F V)
    (h_inv : ∀ α : A, ∀ u ∈ U_sub α, T u ∈ U_sub α) : True := by
  have _ := h_ne
  have _ := T
  have _ := U_sub
  have _ := h_inv
  fail_if_success
    (have _ : ¬ (∀ u ∈ (⨅ α : A, U_sub α), T u ∈ (⨅ α : A, U_sub α)) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ u ∈ (⨅ α : A, U_sub α), T u ∈ (⨅ α : A, U_sub α)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.Checks.invariant_subspace_sum_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_sum_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter1.Checks
