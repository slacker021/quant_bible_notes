import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.SynthesisMapCharacterization

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Checks for Synthesis-Map Characterization of Spanning and Linear Independence
# Markdown Proof: [[Proof of Synthesis-Map Characterization of Spanning and Linear Independence]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

/--
Hypothesis-sensitivity counterexample: a linearly dependent list in `ℝ` yields a non-injective
synthesis map. Taking `v₁ = 1` and `v₂ = 1` gives `T(1, -1) = 0 = T(0, 0)` with `(1, -1) ≠ (0, 0)`.
-/
lemma dependent_list_not_injective :
    ∃ (v : Fin 2 → ℝ),
      ¬ LinearIndependent ℝ v ∧
      ¬ Function.Injective (synthesisMap (𝔽 := ℝ) v) := by
  let v : Fin 2 → ℝ := fun _ => (1 : ℝ)
  have h_not_inj : ¬ Function.Injective (synthesisMap (𝔽 := ℝ) v) := by
    intro h_inj
    let z : Fin 2 → ℝ := fun i => if i = 0 then (1 : ℝ) else -1
    have h_eq : synthesisMap (𝔽 := ℝ) v z = synthesisMap (𝔽 := ℝ) v 0 := by
      simp [synthesisMap, v, z]
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
      norm_num
    have h_z_zero : z = 0 := h_inj h_eq
    have h_one_zero : (1 : ℝ) = 0 := congrFun h_z_zero 0
    exact one_ne_zero h_one_zero
  exact ⟨v,
    fun h_li => h_not_inj ((synthesis_map_injective_iff_linear_independent v).mp h_li),
    h_not_inj⟩

/--
Poison-pill smoke test: confirms that standard automated tactics cannot derive the negation of
`synthesis_map_surjective_iff_span` from its ambient hypotheses.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (v : Fin m → V) :
    Submodule.span 𝔽 (Set.range v) = ⊤ ↔ Function.Surjective (synthesisMap (𝔽 := 𝔽) v) := by
  fail_if_success exact absurd (synthesis_map_surjective_iff_span v)
  exact synthesis_map_surjective_iff_span v

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.dependent_list_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dependent_list_not_injective

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
