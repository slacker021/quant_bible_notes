import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.ImagePreservationLinearIndependenceSpan

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Checks for Image Preservation of Linear Independence and Spanning Lists
# Markdown Proof: [[Proof of Image Preservation of Linear Independence and Spanning Lists]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

/--
Hypothesis-sensitivity counterexample: dropping injectivity in Proposition 1 breaks
preservation of linear independence. The zero linear map `0 : ℝ →ₗ[ℝ] ℝ` maps the
linearly independent singleton list `v = fun _ : Fin 1 => (1 : ℝ)` to the zero list,
which is not linearly independent.
-/
lemma non_injective_does_not_preserve_linear_independence :
    ∃ (T : ℝ →ₗ[ℝ] ℝ) (v : Fin 1 → ℝ),
      LinearIndependent ℝ v ∧
      ¬ Function.Injective T ∧
      ¬ LinearIndependent ℝ (T ∘ v) := by
  let T : ℝ →ₗ[ℝ] ℝ := 0
  let v : Fin 1 → ℝ := fun _ => (1 : ℝ)
  have h_indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun (congrArg (fun x => fun _ : Unit => x) hc) ()
    simp [v] at h0
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h0
  have h_not_inj : ¬ Function.Injective T := by
    intro h_inj
    have h_eq : T 0 = T 1 := by simp [T]
    exact zero_ne_one (h_inj h_eq)
  have h_not_indep : ¬ LinearIndependent ℝ (T ∘ v) := by
    intro h_img_indep
    rw [Fintype.linearIndependent_iff] at h_img_indep
    have h_sum : ∑ i : Fin 1, (1 : ℝ) • (T ∘ v) i = 0 := by simp [T]
    exact one_ne_zero (h_img_indep (fun _ => (1 : ℝ)) h_sum 0)
  exact ⟨T, v, h_indep, h_not_inj, h_not_indep⟩

/--
Poison-pill smoke test: confirms that standard automated tactics cannot derive the negation
of `injective_preserves_linear_independence` from its hypotheses.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W)
    {n : ℕ}
    (v : Fin n → V)
    (h_inj : Function.Injective T)
    (h_indep : LinearIndependent 𝔽 v) :
    LinearIndependent 𝔽 (T ∘ v) := by
  fail_if_success exact absurd (injective_preserves_linear_independence T v h_inj h_indep)
  exact injective_preserves_linear_independence T v h_inj h_indep

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.non_injective_does_not_preserve_linear_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_injective_does_not_preserve_linear_independence

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
