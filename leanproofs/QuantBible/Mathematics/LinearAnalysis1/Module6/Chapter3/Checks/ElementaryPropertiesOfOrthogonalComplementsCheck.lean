import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.ElementaryPropertiesOfOrthogonalComplements

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.ElementaryPropertiesOfOrthogonalComplements
# Markdown Proof: [[Proof of Elementary Properties of Orthogonal Complements]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that removing the subset inclusion premise `G ⊆ H` in Part (e)
-- allows `H⊥ ⊆ G⊥` to fail in `ℝ²`.
/--
Demonstrates that removing the inclusion premise `G ⊆ H` admits concrete subsets
`G = {(1, 0)}` and `H = {(0, 1)}` of `ℝ²` such that `H⊥` is not contained in `G⊥`.
-/
lemma orth_comp_antitone_sensitivity_counterexample :
    ∃ (G H : Set (EuclideanSpace ℝ (Fin 2))),
      ¬ (G ⊆ H) ∧
      ¬ ({v : EuclideanSpace ℝ (Fin 2) | ∀ u ∈ H, inner ℝ u v = 0} ⊆
        {v : EuclideanSpace ℝ (Fin 2) | ∀ u ∈ G, inner ℝ u v = 0}) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨{e₀}, {e₁}, ?_, ?_⟩
  · intro h_sub
    have h_eq : e₀ = e₁ := Set.mem_singleton_iff.mp (h_sub (Set.mem_singleton e₀))
    have h_coord : e₀ 0 = e₁ 0 := congrArg (fun x => x 0) h_eq
    simp [e₀, e₁] at h_coord
  · intro h_orth
    have h_mem_H : e₀ ∈ {v : EuclideanSpace ℝ (Fin 2) | ∀ u ∈ ({e₁} : Set _), inner ℝ u v = 0} := by
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      simp [e₀, e₁, EuclideanSpace.inner_single_left]
    have h_zero : inner ℝ e₀ e₀ = 0 := h_orth h_mem_H e₀ (Set.mem_singleton e₀)
    have h_one : inner ℝ e₀ e₀ = 1 := by
      simp [e₀, EuclideanSpace.inner_single_left]
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (G H : Set V)
    (h_sub : G ⊆ H) : True := by
  have _ := h_sub
  fail_if_success
    (have _ : ¬ ({v : V | ∀ u ∈ H, inner 𝕜 u v = 0} ⊆ {v : V | ∀ u ∈ G, inner 𝕜 u v = 0}) := by
      aesop)
  fail_if_success
    (have _ : ¬ ({v : V | ∀ u ∈ H, inner 𝕜 u v = 0} ⊆ {v : V | ∀ u ∈ G, inner 𝕜 u v = 0}) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.Checks.orth_comp_antitone_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orth_comp_antitone_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.Checks
