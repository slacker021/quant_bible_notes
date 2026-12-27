-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 2 - Null Spaces and Ranges
# Target: Theorem: The Range of a Linear Map Is a Subspace
# Markdown Proof: [[Proof that the Range Is a Subspace]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, 3.19 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary scalar field `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[AddCommGroup W]`, `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Shows that for any linear map `T : V →ₗ[F] W` between vector spaces over a field `F`,
the range `{w ∈ W | ∃ v ∈ V, T v = w}` forms a submodule (subspace) of `W`.
-/
theorem range_is_a_subspace
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) :
    ∃ S : Submodule F W, ∀ w : W, w ∈ S ↔ ∃ v : V, T v = w := by
  -- Milestone 1: Additive identity lies in the range because `T 0 = 0`.
  have h_zero : ∃ v : V, T v = 0 := ⟨0, T.map_zero⟩
  -- Milestone 2: Closure under addition follows from additivity of `T`.
  have h_add :
      ∀ {w₁ w₂ : W}, (∃ v₁ : V, T v₁ = w₁) → (∃ v₂ : V, T v₂ = w₂) →
        ∃ v : V, T v = w₁ + w₂ := by
    intro w₁ w₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
    refine ⟨v₁ + v₂, ?_⟩
    calc
      T (v₁ + v₂) = T v₁ + T v₂ := T.map_add v₁ v₂
      _ = w₁ + w₂ := by rw [hv₁, hv₂]
  -- Milestone 3: Closure under scalar multiplication follows from homogeneity of `T`.
  have h_smul :
      ∀ (a : F) {w : W}, (∃ v : V, T v = w) → ∃ v : V, T v = a • w := by
    intro a w ⟨v, hv⟩
    refine ⟨a • v, ?_⟩
    calc
      T (a • v) = a • T v := T.map_smul a v
      _ = a • w := by rw [hv]
  -- Assemble the submodule via the subspace criterion.
  refine ⟨{
    carrier := {w : W | ∃ v : V, T v = w}
    zero_mem' := h_zero
    add_mem' := h_add
    smul_mem' := h_smul
  }, ?_⟩
  intro w
  rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the standard inclusion `T : ℝ →ₗ[ℝ] ℝ × ℝ` given by `T x = (x, 0)`
satisfies the hypotheses with a non-trivial range containing `(1, 0) ≠ (0, 0)`.
-/
lemma range_is_a_subspace_witness :
    ∃ (T : ℝ →ₗ[ℝ] ℝ × ℝ) (S : Submodule ℝ (ℝ × ℝ)),
      (∀ w : ℝ × ℝ, w ∈ S ↔ ∃ x : ℝ, T x = w) ∧
      ((1 : ℝ), (0 : ℝ)) ∈ S ∧
      ((0 : ℝ), (1 : ℝ)) ∉ S := by
  let T : ℝ →ₗ[ℝ] ℝ × ℝ := {
    toFun := fun x => (x, 0)
    map_add' := fun x y => by simp
    map_smul' := fun r x => by simp
  }
  obtain ⟨S, hS⟩ := range_is_a_subspace T
  refine ⟨T, S, hS, ?_, ?_⟩
  · exact (hS (1, 0)).mpr ⟨1, rfl⟩
  · intro h_mem
    obtain ⟨x, hx⟩ := (hS (0, 1)).mp h_mem
    have h_snd : (0 : ℝ) = 1 := congrArg Prod.snd hx
    norm_num at h_snd

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.range_is_a_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_is_a_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.range_is_a_subspace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_is_a_subspace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
