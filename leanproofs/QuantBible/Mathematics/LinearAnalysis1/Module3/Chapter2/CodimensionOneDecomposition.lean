-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Volume: Linear Analysis 1 - Module 3: Finite-Dimensional Linear Mappings
# Chapter: Chapter 2 - Null Spaces and Ranges
# Target: Proposition: Codimension-One Decomposition for Nonzero Linear Functionals
# Markdown Proof: [[Proof of Codimension-One Decomposition for Nonzero Linear Functionals]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3B / 3F (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to any field `𝔽` with `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the codimension-one direct-sum decomposition `V = ker φ ⊕ span {u}`
for a nonzero linear functional `φ : V →ₗ[𝔽] 𝔽` and any vector `u ∉ ker φ`,
expressed as `IsCompl (LinearMap.ker φ) (Submodule.span 𝔽 {u})`.
-/
theorem codimension_one_decomposition
    {𝔽 V : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    (φ : V →ₗ[𝔽] 𝔽)
    (h_nonzero : φ ≠ 0)
    (u : V)
    (hu : u ∉ LinearMap.ker φ) :
    IsCompl (LinearMap.ker φ) (Submodule.span 𝔽 {u}) := by
  have _ := h_nonzero
  -- Milestone 1: Since `u ∉ ker φ`, `φ u ≠ 0` in the field `𝔽`.
  have h_phi_u_ne : φ u ≠ 0 := by
    intro h_eq
    exact hu (LinearMap.mem_ker.mpr h_eq)
  -- Milestone 2: Spanning sum `ker φ ⊔ span {u} = ⊤`.
  have h_sup : LinearMap.ker φ ⊔ Submodule.span 𝔽 {u} = ⊤ := by
    apply top_unique
    intro v _
    let a : 𝔽 := φ v * (φ u)⁻¹
    let x : V := v - a • u
    have h_x_ker : x ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      calc
        φ x = φ (v - a • u) := rfl
        _ = φ v - φ (a • u) := map_sub φ v (a • u)
        _ = φ v - a • φ u := by rw [map_smul]
        _ = φ v - (φ v * (φ u)⁻¹) * φ u := rfl
        _ = φ v - φ v * ((φ u)⁻¹ * φ u) := by rw [mul_assoc]
        _ = φ v - φ v * 1 := by rw [inv_mul_cancel₀ h_phi_u_ne]
        _ = φ v - φ v := by rw [mul_one]
        _ = 0 := sub_self (φ v)
    have h_au_span : a • u ∈ Submodule.span 𝔽 {u} :=
      Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton u))
    have h_decomp : v = x + a • u := (sub_add_cancel v (a • u)).symm
    rw [h_decomp]
    exact Submodule.add_mem_sup h_x_ker h_au_span
  -- Milestone 3: Zero intersection `ker φ ⊓ span {u} = ⊥`.
  have h_inf : LinearMap.ker φ ⊓ Submodule.span 𝔽 {u} = ⊥ := by
    apply bot_unique
    intro w hw
    rcases hw with ⟨hw_ker, hw_span⟩
    change w ∈ LinearMap.ker φ at hw_ker
    change w ∈ Submodule.span 𝔽 {u} at hw_span
    rw [Submodule.mem_span_singleton] at hw_span
    rcases hw_span with ⟨a, rfl⟩
    rw [LinearMap.mem_ker] at hw_ker
    have h_mul_zero : a * φ u = 0 := by
      calc
        a * φ u = a • φ u := rfl
        _ = φ (a • u) := (map_smul φ a u).symm
        _ = 0 := hw_ker
    have ha_zero : a = 0 := by
      rcases mul_eq_zero.mp h_mul_zero with ha | hpu
      · exact ha
      · exact (h_phi_u_ne hpu).elim
    rw [ha_zero, zero_smul]
    exact Submodule.zero_mem ⊥
  exact ⟨disjoint_iff.mpr h_inf, codisjoint_iff.mpr h_sup⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `codimension_one_decomposition` are jointly satisfiable
by `V = ℝ²`, `φ(x₁, x₂) = x₁`, and `u = (1, 0) ∉ ker φ`, with a non-trivial null space.
-/
lemma codimension_one_decomposition_witness :
    ∃ (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (u : Fin 2 → ℝ),
      φ ≠ 0 ∧
      u ∉ LinearMap.ker φ ∧
      IsCompl (LinearMap.ker φ) (Submodule.span ℝ {u}) ∧
      (∃ w ∈ LinearMap.ker φ, w ≠ 0) := by
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let u : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hu : u ∉ LinearMap.ker φ := by
    intro h_mem
    have h_zero : φ u = 0 := LinearMap.mem_ker.mp h_mem
    norm_num [φ, u] at h_zero
  have h_nonzero : φ ≠ 0 := by
    intro h_eq
    apply hu
    rw [h_eq]
    exact LinearMap.mem_ker.mpr rfl
  refine ⟨φ, u, h_nonzero, hu, codimension_one_decomposition φ h_nonzero u hu, ?_⟩
  refine ⟨fun i => if i = 1 then 1 else 0, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    norm_num [φ]
  · intro h_eq
    have h1 := congr_fun h_eq 1
    norm_num at h1

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.codimension_one_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms codimension_one_decomposition

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.codimension_one_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms codimension_one_decomposition_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
