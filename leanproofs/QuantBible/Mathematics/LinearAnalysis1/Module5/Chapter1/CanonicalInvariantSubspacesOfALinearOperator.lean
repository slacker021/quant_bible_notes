-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5 - Eigenvalues and Eigenvectors, Chapter 1 (Invariant Subspaces)
# Target: Canonical Invariant Subspaces of a Linear Operator
# Markdown Proof: [[Proof of Canonical Invariant Subspaces of a Linear Operator]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5A
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ/ℂ to an arbitrary `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Part1

/--
Part 1: If a subspace `U` of `V` is invariant under a linear operator `T`,
then the restriction of `T` to `U` is a well-defined linear operator on `U`.
-/
theorem restriction_is_linear
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (U : Submodule 𝔽 V)
    (h_inv : ∀ u ∈ U, T u ∈ U) :
    ∃ (T_U : U →ₗ[𝔽] U), ∀ u : U, (T_U u : V) = T (u : V) := by
  -- Milestone 1: Define the restricted operator using invariance of `U`.
  let T_U : U →ₗ[𝔽] U :=
    { toFun := fun u => ⟨T u.val, h_inv u.val u.property⟩
      map_add' := fun u₁ u₂ => by
        -- Additivity follows from linearity of `T` on `V`.
        apply Subtype.ext
        exact T.map_add u₁.val u₂.val
      map_smul' := fun c u => by
        -- Homogeneity follows from linearity of `T` on `V`.
        apply Subtype.ext
        exact T.map_smul c u.val }
  exact ⟨T_U, fun _ => rfl⟩

end Part1

section Part2

/--
Part 2 (1): The zero subspace `{0}` is invariant under every linear operator `T`.
-/
theorem bot_invariant
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    ∀ u ∈ (⊥ : Submodule 𝔽 V), T u ∈ (⊥ : Submodule 𝔽 V) := by
  intro u hu
  have h_eq : u = 0 := (Submodule.mem_bot 𝔽).mp hu
  rw [h_eq, T.map_zero]
  exact Submodule.zero_mem ⊥

/--
Part 2 (2): The ambient space `V` is invariant under every linear operator `T`.
-/
theorem top_invariant
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    ∀ u ∈ (⊤ : Submodule 𝔽 V), T u ∈ (⊤ : Submodule 𝔽 V) := by
  intro _ _
  exact Submodule.mem_top

/--
Part 2 (3): The null space `ker T` is invariant under every linear operator `T`.
-/
theorem ker_invariant
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    ∀ u ∈ LinearMap.ker T, T u ∈ LinearMap.ker T := by
  intro u hu
  have h_zero : T u = 0 := LinearMap.mem_ker.mp hu
  rw [h_zero]
  exact Submodule.zero_mem (LinearMap.ker T)

/--
Part 2 (4): The range `range T` is invariant under every linear operator `T`.
-/
theorem range_invariant
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    ∀ u ∈ LinearMap.range T, T u ∈ LinearMap.range T := by
  intro u _
  exact ⟨u, rfl⟩

end Part2

section Part3

/--
Part 3 (a): Any subspace `U` contained in `ker T` is invariant under `T`.
-/
theorem invariant_of_le_ker
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (U : Submodule 𝔽 V)
    (h_le : U ≤ LinearMap.ker T) :
    ∀ u ∈ U, T u ∈ U := by
  intro u hu
  have h_ker : u ∈ LinearMap.ker T := h_le hu
  have h_zero : T u = 0 := LinearMap.mem_ker.mp h_ker
  rw [h_zero]
  exact U.zero_mem

/--
Part 3 (b): Any subspace `U` containing `range T` is invariant under `T`.
-/
theorem invariant_of_range_le
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (U : Submodule 𝔽 V)
    (h_le : LinearMap.range T ≤ U) :
    ∀ u ∈ U, T u ∈ U := by
  intro u _
  have h_range : T u ∈ LinearMap.range T := ⟨u, rfl⟩
  exact h_le h_range

end Part3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all three parts are simultaneously satisfied by a non-degenerate
projection operator on `ℝ × ℝ` onto `span{(1, 0)}`.
-/
lemma canonical_invariant_subspaces_witness :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (U : Submodule ℝ (ℝ × ℝ)),
      (∀ u ∈ U, T u ∈ U) ∧
      LinearMap.range T ≤ U ∧
      (∃ u ∈ U, u ≠ 0) ∧
      (∃ v ∈ LinearMap.ker T, v ≠ 0) ∧
      T ≠ 0 := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1, 0)
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  let U : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
  have h_range : LinearMap.range T ≤ U := by
    rintro _ ⟨p, rfl⟩
    have h_eq : T p = p.1 • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp [T]
    rw [h_eq]
    exact Submodule.smul_mem U p.1 (Submodule.subset_span rfl)
  refine ⟨T, U, ?_, h_range, ?_, ?_, ?_⟩
  · exact invariant_of_range_le T U h_range
  · refine ⟨(1, 0), Submodule.subset_span rfl, ?_⟩
    intro h_eq
    have h1 : (1 : ℝ) = 0 := congr_arg Prod.fst h_eq
    norm_num at h1
  · refine ⟨(0, 1), ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      ext <;> simp [T]
    · intro h_eq
      have h2 : (1 : ℝ) = 0 := congr_arg Prod.snd h_eq
      norm_num at h2
  · intro hT
    have h_eval : T (1, 0) = (0 : ℝ × ℝ) := by rw [hT]; rfl
    have h1 : (1 : ℝ) = 0 := congr_arg Prod.fst h_eval
    norm_num at h1

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.restriction_is_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restriction_is_linear

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.bot_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bot_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.top_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms top_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.ker_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.range_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.invariant_of_le_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_of_le_ker

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.invariant_of_range_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_of_range_le

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.canonical_invariant_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_invariant_subspaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
