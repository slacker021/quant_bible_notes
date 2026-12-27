-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NullSpaceCriterionForInjectivity

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Synthesis-Map Characterization of Spanning and Linear Independence
# Markdown Proof: [[Proof of Synthesis-Map Characterization of Spanning and Linear Independence]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3.A
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `𝔽`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
The synthesis linear map associated with a finite list `v : Fin m → V`, sending a coordinate
tuple `z : Fin m → 𝔽` to the linear combination `∑ k : Fin m, z k • v k`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3.A,
ISBN 978-3-031-41025-3.
-/
def synthesisMap
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (v : Fin m → V) : (Fin m → 𝔽) →ₗ[𝔽] V :=
  { toFun := fun z => ∑ k : Fin m, z k • v k
    map_add' := fun z w => by
      calc
        ∑ k : Fin m, (z k + w k) • v k
            = ∑ k : Fin m, (z k • v k + w k • v k) := by
              refine Finset.sum_congr rfl fun k _ => add_smul (z k) (w k) (v k)
        _ = (∑ k : Fin m, z k • v k) + ∑ k : Fin m, w k • v k := Finset.sum_add_distrib
    map_smul' := fun c z => by
      calc
        ∑ k : Fin m, (c * z k) • v k
            = ∑ k : Fin m, c • (z k • v k) := by
              refine Finset.sum_congr rfl fun k _ => mul_smul c (z k) (v k)
        _ = c • ∑ k : Fin m, z k • v k := (Finset.smul_sum).symm }

/--
Verifies that `synthesisMap` agrees with Mathlib's `Fintype.linearCombination`.
-/
lemma synthesis_map_bridge
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (v : Fin m → V) :
    synthesisMap (𝔽 := 𝔽) v = Fintype.linearCombination 𝔽 v := by
  ext z
  rfl

-- Zone 5: Primary Target Theorems
section Proposition1

/--
Proposition 1: A finite list `v : Fin m → V` spans `V` if and only if its synthesis map
`synthesisMap v` is surjective.
-/
theorem synthesis_map_surjective_iff_span
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (v : Fin m → V) :
    Submodule.span 𝔽 (Set.range v) = ⊤ ↔ Function.Surjective (synthesisMap (𝔽 := 𝔽) v) := by
  have h_range_eq_span :
      LinearMap.range (synthesisMap (𝔽 := 𝔽) v) = Submodule.span 𝔽 (Set.range v) := by
    rw [synthesis_map_bridge, Fintype.range_linearCombination]
  rw [← h_range_eq_span, LinearMap.range_eq_top]

end Proposition1

section Proposition2

/--
Proposition 2: A finite list `v : Fin m → V` is linearly independent in `V` if and only if its
synthesis map `synthesisMap v` is injective.
-/
theorem synthesis_map_injective_iff_linear_independent
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (v : Fin m → V) :
    LinearIndependent 𝔽 v ↔ Function.Injective (synthesisMap (𝔽 := 𝔽) v) := by
  rw [synthesis_map_bridge]
  exact Fintype.linearIndependent_iff.trans (by
    constructor
    · intro h_li
      rw [null_space_criterion_for_injectivity]
      ext z
      constructor
      · intro hz
        have h_sum_zero : ∑ k : Fin m, z k • v k = 0 := hz
        exact funext (h_li z h_sum_zero)
      · intro hz
        have h_z_zero : z = 0 := hz
        rw [h_z_zero]
        exact (LinearMap.ker (Fintype.linearCombination 𝔽 v)).zero_mem
    · intro h_inj z h_sum_zero
      have h_ker : Fintype.linearCombination 𝔽 v z = 0 := h_sum_zero
      have h_ker_eq_bot : LinearMap.ker (Fintype.linearCombination 𝔽 v) = ⊥ :=
        (null_space_criterion_for_injectivity (Fintype.linearCombination 𝔽 v)).mp h_inj
      have h_mem : z ∈ LinearMap.ker (Fintype.linearCombination 𝔽 v) := h_ker
      rw [h_ker_eq_bot] at h_mem
      have h_z_zero : z = 0 := h_mem
      intro k
      exact congrFun h_z_zero k)

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of both propositions are jointly satisfiable on `V = Fin 2 → ℝ`
with the standard basis `v₁ = (1, 0)` and `v₂ = (0, 1)`, for which `synthesisMap v` is both
surjective and injective.
-/
lemma synthesis_map_characterization_witness :
    ∃ (v : Fin 2 → (Fin 2 → ℝ)),
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      Function.Surjective (synthesisMap (𝔽 := ℝ) v) ∧
      LinearIndependent ℝ v ∧
      Function.Injective (synthesisMap (𝔽 := ℝ) v) ∧
      Nontrivial (Fin 2 → ℝ) := by
  let v : Fin 2 → (Fin 2 → ℝ) := fun i j => if i = j then (1 : ℝ) else 0
  have h_id : ∀ z : Fin 2 → ℝ, synthesisMap (𝔽 := ℝ) v z = z := by
    intro z
    ext j
    simp [synthesisMap, v]
  have h_surj : Function.Surjective (synthesisMap (𝔽 := ℝ) v) := by
    intro z
    exact ⟨z, h_id z⟩
  have h_inj : Function.Injective (synthesisMap (𝔽 := ℝ) v) := by
    intro z w h_eq
    calc
      z = synthesisMap (𝔽 := ℝ) v z := (h_id z).symm
      _ = synthesisMap (𝔽 := ℝ) v w := h_eq
      _ = w := h_id w
  exact ⟨v,
    (synthesis_map_surjective_iff_span v).mpr h_surj,
    h_surj,
    (synthesis_map_injective_iff_linear_independent v).mpr h_inj,
    h_inj,
    inferInstance⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.synthesis_map_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthesis_map_bridge

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.synthesis_map_surjective_iff_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthesis_map_surjective_iff_span

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.synthesis_map_injective_iff_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthesis_map_injective_iff_linear_independent

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.synthesis_map_characterization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthesis_map_characterization_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
