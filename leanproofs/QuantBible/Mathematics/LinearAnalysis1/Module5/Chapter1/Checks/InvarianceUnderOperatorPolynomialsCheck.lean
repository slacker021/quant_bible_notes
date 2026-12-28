import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.InvarianceUnderOperatorPolynomials

/-!
# Audit File: InvarianceUnderOperatorPolynomials
# Markdown Proof: [[Proof of Invariance of Null Spaces, Ranges, and Subspaces ...]]
# Purpose: Hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the `T`-invariance premise on `U` admits a concrete
operator `T`, polynomial `p`, and subspace `U` on `ℝ × ℝ` such that `p(T)` does
not leave `U` invariant.
-/
lemma invariant_subspace_aeval_sensitivity_counterexample :
    ∃ (T : Module.End ℝ (ℝ × ℝ))
      (U : Submodule ℝ (ℝ × ℝ))
      (p : ℝ[X]),
      ¬ (∀ u ∈ U, T u ∈ U) ∧
      ¬ (∀ u ∈ U, (aeval T p) u ∈ U) := by
  let T : Module.End ℝ (ℝ × ℝ) :=
    { toFun := fun x => (x.2, x.1)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  let U : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
  let p : ℝ[X] := X
  have h_not_mem : ((0 : ℝ), (1 : ℝ)) ∉ U := by
    intro h
    rw [Submodule.mem_span_singleton] at h
    rcases h with ⟨c, hc⟩
    have h2 : (0 : ℝ) = 1 := by
      have := congrArg Prod.snd hc
      simp at this
    norm_num at h2
  have h_not_inv : ¬ (∀ u ∈ U, T u ∈ U) := by
    intro h
    have h1 : T (1, 0) ∈ U := h (1, 0) (Submodule.subset_span (Set.mem_singleton _))
    exact h_not_mem (by simpa [T] using h1)
  have h_not_aeval : ¬ (∀ u ∈ U, (aeval T p) u ∈ U) := by
    intro h
    have h1 : (aeval T p) (1, 0) ∈ U := h (1, 0) (Submodule.subset_span (Set.mem_singleton _))
    exact h_not_mem (by simpa [T, p] using h1)
  exact ⟨T, U, p, h_not_inv, h_not_aeval⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (T : Module.End K V)
    (U : Submodule K V)
    (p : K[X])
    (h_inv : ∀ u ∈ U, T u ∈ U) : True := by
  have _ := (T, U, p)
  have _ := h_inv
  fail_if_success
    (have _ : ¬ (∀ u ∈ U, (aeval T p) u ∈ U) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ u ∈ U, (aeval T p) u ∈ U) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.invariant_subspace_aeval_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_aeval_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
