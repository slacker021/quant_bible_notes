-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings - Chapter 1
# Target: Theorem: Vector Space Structure of the Space of Linear Maps
# Markdown Proof: [[Proof of Vector Space Structure of the Space of Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.6
# Signature Fidelity Note: The Markdown statement takes `F ∈ {ℝ, ℂ}`; this formalization
  generalizes cleanly to any field `F` with `[Field F]`. Additional Lean-only technical
  typeclasses: `[AddCommGroup V]`, `[Module F V]`, `[AddCommGroup W]`, and `[Module F W]`.
  All vector space axioms and subspace closure properties are proven directly from the
  canonical `Module` instance on the ambient function space `V → W`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- No novel repository types are introduced; all definitions use canonical Mathlib types.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Characterizes a function `f : V → W` as a linear map over `F` via additivity
and homogeneity.
-/
private def IsLinearMapPred {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V → W) : Prop :=
  (∀ u v : V, f (u + v) = f u + f v) ∧ (∀ (a : F) (v : V), f (a • v) = a • f v)

-- Zone 5: Primary Target Theorem
/--
Establishes that the set of linear maps from `V` to `W` over a field `F` forms a
subspace of the ambient function space `V → W` under pointwise addition and scalar
multiplication, and therefore inherits a vector space structure over `F`.
-/
theorem vector_space_structure_of_linear_maps
    (F V W : Type*)
    [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] :
    ∃ L : Submodule F (V → W),
      (L : Set (V → W)) =
        {f : V → W | (∀ u v : V, f (u + v) = f u + f v) ∧
                     (∀ (a : F) (v : V), f (a • v) = a • f v)} := by
  refine ⟨{
    carrier := {f : V → W | IsLinearMapPred f}
    add_mem' := ?_
    zero_mem' := ?_
    smul_mem' := ?_
  }, rfl⟩
  · -- Milestone 1: Closure under pointwise addition.
    intro S T hS hT
    rcases hS with ⟨hS_add, hS_smul⟩
    rcases hT with ⟨hT_add, hT_smul⟩
    constructor
    · intro u v
      calc
        (S + T) (u + v) = S (u + v) + T (u + v) := rfl
        _ = (S u + S v) + (T u + T v) := by rw [hS_add, hT_add]
        _ = (S u + T u) + (S v + T v) := add_add_add_comm (S u) (S v) (T u) (T v)
        _ = (S + T) u + (S + T) v := rfl
    · intro a v
      calc
        (S + T) (a • v) = S (a • v) + T (a • v) := rfl
        _ = a • S v + a • T v := by rw [hS_smul, hT_smul]
        _ = a • (S v + T v) := (smul_add a (S v) (T v)).symm
        _ = a • ((S + T) v) := rfl
  · -- Milestone 2: Additive identity (zero map) satisfies additivity and homogeneity.
    constructor
    · intro u v
      calc
        (0 : V → W) (u + v) = 0 := rfl
        _ = (0 : W) + 0 := (add_zero 0).symm
        _ = (0 : V → W) u + (0 : V → W) v := rfl
    · intro a v
      calc
        (0 : V → W) (a • v) = 0 := rfl
        _ = a • (0 : W) := (smul_zero a).symm
        _ = a • (0 : V → W) v := rfl
  · -- Milestone 3: Closure under pointwise scalar multiplication.
    intro a T hT
    rcases hT with ⟨hT_add, hT_smul⟩
    constructor
    · intro u v
      calc
        (a • T) (u + v) = a • T (u + v) := rfl
        _ = a • (T u + T v) := by rw [hT_add]
        _ = a • T u + a • T v := smul_add a (T u) (T v)
        _ = (a • T) u + (a • T) v := rfl
    · intro b v
      calc
        (a • T) (b • v) = a • T (b • v) := rfl
        _ = a • (b • T v) := by rw [hT_smul]
        _ = (a * b) • T v := (mul_smul a b (T v)).symm
        _ = (b * a) • T v := by rw [mul_comm]
        _ = b • (a • T v) := mul_smul b a (T v)
        _ = b • ((a • T) v) := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the subspace of linear maps from `Fin 2 → ℝ` to `ℝ` is non-empty
and contains two distinct non-zero coordinate projections `T₁` and `T₂`.
-/
lemma vector_space_structure_of_linear_maps_witness :
    ∃ (L : Submodule ℝ ((Fin 2 → ℝ) → ℝ)),
      (L : Set ((Fin 2 → ℝ) → ℝ)) =
        {f : (Fin 2 → ℝ) → ℝ |
          (∀ u v : Fin 2 → ℝ, f (u + v) = f u + f v) ∧
          (∀ (a : ℝ) (v : Fin 2 → ℝ), f (a • v) = a • f v)} ∧
      ∃ T₁ ∈ L, ∃ T₂ ∈ L, T₁ ≠ 0 ∧ T₂ ≠ 0 ∧ T₁ ≠ T₂ := by
  obtain ⟨L, hL⟩ := vector_space_structure_of_linear_maps ℝ (Fin 2 → ℝ) ℝ
  let T₁ : (Fin 2 → ℝ) → ℝ := fun x => x 0
  let T₂ : (Fin 2 → ℝ) → ℝ := fun x => x 1
  have hT₁_mem : T₁ ∈ L := by
    change T₁ ∈ (L : Set ((Fin 2 → ℝ) → ℝ))
    rw [hL]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hT₂_mem : T₂ ∈ L := by
    change T₂ ∈ (L : Set ((Fin 2 → ℝ) → ℝ))
    rw [hL]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hT₁_ne : T₁ ≠ 0 := by
    intro h
    have h_val := congrFun h (fun i => if i = 0 then (1 : ℝ) else 0)
    simp [T₁] at h_val
  have hT₂_ne : T₂ ≠ 0 := by
    intro h
    have h_val := congrFun h (fun i => if i = 1 then (1 : ℝ) else 0)
    simp [T₂] at h_val
  have h_diff : T₁ ≠ T₂ := by
    intro h
    have h_val := congrFun h (fun i => if i = 0 then (1 : ℝ) else 0)
    simp [T₁, T₂] at h_val
  exact ⟨L, hL, T₁, hT₁_mem, T₂, hT₂_mem, hT₁_ne, hT₂_ne, h_diff⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.vector_space_structure_of_linear_maps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_space_structure_of_linear_maps

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.vector_space_structure_of_linear_maps_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_space_structure_of_linear_maps_witness

end QuantBible.LinearAnalysis1.Module3.Chapter1
