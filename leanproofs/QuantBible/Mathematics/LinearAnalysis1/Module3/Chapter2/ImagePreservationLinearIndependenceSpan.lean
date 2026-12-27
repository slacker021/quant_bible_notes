-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NullSpaceCriterionForInjectivity

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Propositions 1 & 2: Image Preservation of Linear Independence and Spanning Lists
# Markdown Proof: [[Proof of Image Preservation of Linear Independence and Spanning Lists]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3.B
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `𝔽`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorems
/--
Proposition 1: An injective linear map `T : V →ₗ[𝔽] W` maps every linearly independent finite
list `v : Fin n → V` to a linearly independent list `T ∘ v : Fin n → W`.
-/
theorem injective_preserves_linear_independence
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W)
    {n : ℕ}
    (v : Fin n → V)
    (h_inj : Function.Injective T)
    (h_indep : LinearIndependent 𝔽 v) :
    LinearIndependent 𝔽 (T ∘ v) := by
  -- Use the null-space criterion for injectivity to get ker T = ⊥.
  have h_ker : LinearMap.ker T = ⊥ :=
    (null_space_criterion_for_injectivity T).mp h_inj
  -- Verify linear independence directly via linear combinations.
  rw [Fintype.linearIndependent_iff] at h_indep ⊢
  intro c hc
  have h_map_sum : T (∑ i : Fin n, c i • v i) = 0 := by
    calc
      T (∑ i : Fin n, c i • v i)
          = ∑ i : Fin n, T (c i • v i) := map_sum T (fun i => c i • v i) Finset.univ
      _ = ∑ i : Fin n, c i • T (v i) := by
            congr 1
            ext i
            exact map_smul T (c i) (v i)
      _ = 0 := hc
  have h_mem_ker : ∑ i : Fin n, c i • v i ∈ LinearMap.ker T := h_map_sum
  have h_sum_zero : ∑ i : Fin n, c i • v i = 0 := by
    rw [h_ker] at h_mem_ker
    exact h_mem_ker
  exact h_indep c h_sum_zero

/--
Proposition 2: A linear map `T : V →ₗ[𝔽] W` maps every spanning finite list `v : Fin n → V`
(with `span(v₁, …, vₙ) = V`) to a list `T ∘ v : Fin n → W` that spans `range T`.
-/
theorem image_preserves_span_range
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W)
    {n : ℕ}
    (v : Fin n → V)
    (h_span : Submodule.span 𝔽 (Set.range v) = ⊤) :
    Submodule.span 𝔽 (Set.range (T ∘ v)) = LinearMap.range T := by
  apply le_antisymm
  · -- Forward inclusion: span(T ∘ v) ≤ range T.
    rw [Submodule.span_le]
    rintro w ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  · -- Reverse inclusion: range T ≤ span(T ∘ v).
    rintro w ⟨x, rfl⟩
    have hx_mem : x ∈ Submodule.span 𝔽 (Set.range v) := by
      rw [h_span]
      trivial
    have h_map_mem : T x ∈ Submodule.map T (Submodule.span 𝔽 (Set.range v)) :=
      Submodule.mem_map_of_mem hx_mem
    rw [Submodule.map_span] at h_map_mem
    have h_img_eq : T '' Set.range v = Set.range (T ∘ v) := by
      ext y
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨v i, ⟨i, rfl⟩, rfl⟩
    rw [h_img_eq] at h_map_mem
    exact h_map_mem

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `injective_preserves_linear_independence` and
`image_preserves_span_range` are jointly satisfiable on `ℝ²` (`Fin 2 → ℝ`) with the
identity linear map `LinearMap.id` and the standard basis `v = fun i => Pi.single i 1`.
-/
lemma image_preservation_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → (Fin 2 → ℝ)),
      Function.Injective T ∧
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      LinearIndependent ℝ (T ∘ v) ∧
      Submodule.span ℝ (Set.range (T ∘ v)) = LinearMap.range T := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.id
  let v : Fin 2 → (Fin 2 → ℝ) := fun i => Pi.single i (1 : ℝ)
  have h_inj : Function.Injective T := Function.injective_id
  have h_indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc i
    simp [v, Pi.single_apply] at hi
    exact hi
  have h_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin 2, x i • v i := by
      ext j
      simp [v, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ (x i) (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨T, v, h_inj, h_indep, h_span,
    injective_preserves_linear_independence T v h_inj h_indep,
    image_preserves_span_range T v h_span⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.injective_preserves_linear_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_preserves_linear_independence

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.image_preserves_span_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_preserves_span_range

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.image_preservation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_preservation_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
