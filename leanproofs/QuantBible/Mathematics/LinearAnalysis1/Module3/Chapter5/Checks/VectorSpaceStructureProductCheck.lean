import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.VectorSpaceStructureProduct

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter5.VectorSpaceStructureProduct
# Markdown Proof: [[Proof of Vector Space Structure of the Product of Vector Spaces]]
# Purpose: Kernel-checked boundary/sensitivity check and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5.Checks

open QuantBible.LinearAnalysis1.Module3.Chapter5

-- Audit 1: Kernel-Checked Boundary/Sensitivity Check
-- Demonstrates that removing the positivity hypothesis `0 < m` admits the degenerate
-- empty product `Fin 0 → ℝ`, which is a subsingleton (no two distinct vectors exist).
/--
Shows that dropping `0 < m` allows the degenerate empty-index product `∀ k : Fin 0, ℝ`,
in which all elements are equal.
-/
lemma vector_space_product_empty_index_subsingleton :
    ∀ u v : ∀ _k : Fin 0, ℝ, u = v := by
  intro u v
  funext k
  exact Fin.elim0 k

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {m : ℕ} (hm : 0 < m)
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module 𝔽 (V k)] : True := by
  have _ := hm
  fail_if_success
    (have _ : ¬ (∀ u v : ∀ k : Fin m, V k, u + v = v + u) := by
      omega)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Check Lemma
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.Checks.vector_space_product_empty_index_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_space_product_empty_index_subsingleton

end QuantBible.LinearAnalysis1.Module3.Chapter5.Checks
