-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic

/-!
# Volume: Linear Analysis 1 - Module 3: Finite-Dimensional Linear Mappings
# Chapter: Chapter 2 - Null Spaces and Ranges
# Target: Theorem: Proof that the Null Space Is a Subspace
# Markdown Proof: [[Proof that the Null Space Is a Subspace]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3B, Result 3.13 (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to any field `𝔽` with `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that the null space `{v ∈ V | T v = 0}` of a linear map `T : V →ₗ[𝔽] W`
is a subspace of `V` by verifying the three subspace criterion axioms.
-/
theorem null_space_is_a_subspace
    {𝔽 V W : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [AddCommGroup W]
    [Module 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    ∃ U : Submodule 𝔽 V, (U : Set V) = {v : V | T v = 0} := by
  -- Milestone 1: Verify the additive identity belongs to the null space.
  have h_zero : (0 : V) ∈ {v : V | T v = 0} := by
    change T 0 = 0
    exact T.map_zero
  -- Milestone 2: Verify closure under vector addition.
  have h_add :
      ∀ {u v : V}, u ∈ {x : V | T x = 0} → v ∈ {x : V | T x = 0} →
        u + v ∈ {x : V | T x = 0} := by
    intro u v hu hv
    calc
      T (u + v) = T u + T v := T.map_add u v
      _ = 0 + 0 := by rw [hu, hv]
      _ = 0 := add_zero 0
  -- Milestone 3: Verify closure under scalar multiplication.
  have h_smul :
      ∀ (c : 𝔽) {u : V}, u ∈ {x : V | T x = 0} → c • u ∈ {x : V | T x = 0} := by
    intro c u hu
    calc
      T (c • u) = c • T u := T.map_smul c u
      _ = c • (0 : W) := by rw [hu]
      _ = 0 := smul_zero c
  -- Milestone 4: Assemble the submodule via the subspace criterion.
  let U : Submodule 𝔽 V :=
    { carrier := {v : V | T v = 0}
      zero_mem' := h_zero
      add_mem' := h_add
      smul_mem' := h_smul }
  exact ⟨U, rfl⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `null_space_is_a_subspace` are jointly satisfiable
by the first-coordinate projection `T(x₁, x₂) = x₁` from `ℝ²` to `ℝ`, whose null space
is non-empty and strictly contained in `ℝ²`.
-/
lemma null_space_is_a_subspace_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (U : Submodule ℝ (Fin 2 → ℝ)),
      (U : Set (Fin 2 → ℝ)) = {v : Fin 2 → ℝ | T v = 0} ∧
      (U : Set (Fin 2 → ℝ)).Nonempty ∧
      (∃ v : Fin 2 → ℝ, v ∉ U) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0
      map_add' := fun u v => rfl
      map_smul' := fun c v => rfl }
  obtain ⟨U, hU⟩ := null_space_is_a_subspace T
  refine ⟨T, U, hU, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [hU]
    exact T.map_zero
  · refine ⟨fun _ => 1, ?_⟩
    intro h_mem
    have h_zero : T (fun _ => 1) = 0 := by
      have h_set : (fun _ : Fin 2 => (1 : ℝ)) ∈ (U : Set (Fin 2 → ℝ)) := h_mem
      rw [hU] at h_set
      exact h_set
    norm_num [T] at h_zero

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.null_space_is_a_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms null_space_is_a_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.null_space_is_a_subspace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms null_space_is_a_subspace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
