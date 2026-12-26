import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.SubadditivityDimDirectSum

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.SubadditivityDimDirectSum
# Markdown Proof: [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that strict inequality holds when the two subspaces have non-trivial
-- intersection, so `V₁ ⊓ V₂ = ⊥` cannot be omitted from the direct-sum equality criterion.
/--
Exhibits two finite-dimensional subspaces of `Polynomial ℝ` with non-trivial intersection
for which `dim (V₁ + V₂) < dim V₁ + dim V₂`, confirming that `iSupIndep` / `V₁ ⊓ V₂ = ⊥`
is necessary for dimension equality.
-/
lemma subadditivity_strict_inequality_counterexample :
    ∃ (V₁ V₂ : Submodule ℝ (Polynomial ℝ)),
      Module.Finite ℝ V₁ ∧
      Module.Finite ℝ V₂ ∧
      V₁ ⊓ V₂ ≠ ⊥ ∧
      Module.finrank ℝ ↥(V₁ ⊔ V₂) ≠ Module.finrank ℝ V₁ + Module.finrank ℝ V₂ := by
  let V₁ : Submodule ℝ (Polynomial ℝ) := Submodule.span ℝ {Polynomial.X}
  refine ⟨V₁, V₁, inferInstance, inferInstance, ?_, ?_⟩
  · intro h_bot
    have h_mem : (Polynomial.X : Polynomial ℝ) ∈ V₁ ⊓ V₁ :=
      ⟨Submodule.subset_span rfl, Submodule.subset_span rfl⟩
    rw [h_bot] at h_mem
    exact Polynomial.X_ne_zero h_mem
  · have h_fin : Module.finrank ℝ V₁ = 1 :=
      finrank_span_singleton Polynomial.X_ne_zero
    rw [sup_idem, h_fin]
    norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (V₁ V₂ : Submodule F V)
    (h_fd₁ : Module.Finite F V₁)
    (h_fd₂ : Module.Finite F V₂) : True := by
  have _ := And.intro h_fd₁ h_fd₂
  fail_if_success
    (have _ : ¬ (Module.finrank F ↥(V₁ ⊔ V₂) = Module.finrank F V₁ + Module.finrank F V₂ ↔
        V₁ ⊓ V₂ = ⊥) := by aesop)
  fail_if_success
    (have _ : ¬ (Module.finrank F ↥(V₁ ⊔ V₂) = Module.finrank F V₁ + Module.finrank F V₂ ↔
        V₁ ⊓ V₂ = ⊥) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks.subadditivity_strict_inequality_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subadditivity_strict_inequality_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks
