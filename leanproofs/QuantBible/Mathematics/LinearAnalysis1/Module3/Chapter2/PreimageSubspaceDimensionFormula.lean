-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.FundamentalTheoremOfLinearMaps

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 2
# Target: Preimage Subspace and Dimension Formula
# Markdown Proof: [[Proof of Preimage Subspace and Dimension Formula]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `F` (generalizing both `ℝ` and `ℂ`). Additional Lean-only technical
  typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, `[AddCommGroup W]`,
  `[Module F W]`, and `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

-- Shared ambient spaces and canonical typeclasses only (no bundled `Prop` premises).
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

-- Zone 5: Primary Target Theorem
/--
Establishes the preimage subspace dimension formula:
for any linear map `T : V →ₗ[F] W` out of a finite-dimensional vector space `V`
and any subspace `U : Submodule F W`, the preimage `U.comap T` is a subspace of `V`
satisfying
`finrank F (U.comap T) = finrank F (ker T) + finrank F (U ⊓ range T)`.
-/
theorem preimage_subspace_dimension_formula
    [FiniteDimensional F V]
    (T : V →ₗ[F] W)
    (U : Submodule F W) :
    Module.finrank F (U.comap T) =
      Module.finrank F (LinearMap.ker T) +
        Module.finrank F (↥(U ⊓ LinearMap.range T)) := by
  -- Define the restriction `S : T⁻¹(U) →ₗ[F] W` by `S v = T v`.
  let S : ↥(U.comap T) →ₗ[F] W := T.comp (U.comap T).subtype
  -- Milestone 1: Identify `ker S` linearly with `ker T`.
  have h_ker_equiv : LinearMap.ker S ≃ₗ[F] LinearMap.ker T :=
    { toFun := fun v =>
        ⟨v.val.val, by
          have hv : S v.val = 0 := LinearMap.mem_ker.mp v.property
          exact LinearMap.mem_ker.mpr hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v =>
        ⟨⟨v.val, by
          have hv : T v.val = 0 := LinearMap.mem_ker.mp v.property
          exact (Submodule.mem_comap).mpr (by rw [hv]; exact U.zero_mem)⟩,
        by
          have hv : T v.val = 0 := LinearMap.mem_ker.mp v.property
          exact LinearMap.mem_ker.mpr hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_ker_eq : Module.finrank F (LinearMap.ker S) = Module.finrank F (LinearMap.ker T) :=
    h_ker_equiv.finrank_eq
  -- Milestone 2: Identify `range S = U ⊓ range T`.
  have h_range_eq : LinearMap.range S = U ⊓ LinearMap.range T := by
    ext w
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      refine ⟨(Submodule.mem_comap).mp hv, ⟨v, rfl⟩⟩
    · rintro ⟨hwU, ⟨v, rfl⟩⟩
      exact ⟨⟨v, (Submodule.mem_comap).mpr hwU⟩, rfl⟩
  -- Milestone 3: Apply the Fundamental Theorem of Linear Maps to `S` and substitute.
  have h_ftlm := fundamental_theorem_of_linear_maps S
  calc
    Module.finrank F (U.comap T)
        = Module.finrank F (LinearMap.ker S) + Module.finrank F (LinearMap.range S) := h_ftlm
    _ = Module.finrank F (LinearMap.ker T) + Module.finrank F (↥(U ⊓ LinearMap.range T)) := by
          rw [h_ker_eq, h_range_eq]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `preimage_subspace_dimension_formula` are
jointly satisfiable by the projection `T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` sending
`(x₀, x₁, x₂)` to `(x₀, x₁)` and the subspace `U = {(y₀, 0) : y₀ ∈ ℝ}`.
-/
lemma preimage_subspace_dimension_formula_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (U : Submodule ℝ (Fin 2 → ℝ)),
      (∃ v ∈ U.comap T, v ≠ 0) ∧
      (∃ v ∈ LinearMap.ker T, v ≠ 0) ∧
      (∃ w ∈ U ⊓ LinearMap.range T, w ≠ 0) ∧
      Module.finrank ℝ (U.comap T) =
        Module.finrank ℝ (LinearMap.ker T) +
          Module.finrank ℝ (↥(U ⊓ LinearMap.range T)) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => x ⟨i.val, Nat.lt_trans i.isLt (by norm_num)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {y | y 1 = 0}
      add_mem' := fun {a b} ha hb => by
        change a 1 + b 1 = 0
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by
        change c * a 1 = 0
        rw [ha, mul_zero] }
  refine ⟨T, U, ?_, ?_, ?_, preimage_subspace_dimension_formula T U⟩
  · refine ⟨fun i => if i = 0 then (1 : ℝ) else 0, ?_, ?_⟩
    · change (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) = 0
      norm_num
    · intro h
      have h0 := congrFun h 0
      norm_num at h0
  · refine ⟨fun i => if i = 2 then (1 : ℝ) else 0, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      ext i
      fin_cases i <;> simp [T]
    · intro h
      have h2 := congrFun h 2
      norm_num at h2
  · refine ⟨fun i => if i = 0 then (1 : ℝ) else 0, ⟨?_, ?_⟩, ?_⟩
    · change (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0
      norm_num
    · refine ⟨fun i => if i = 0 then (1 : ℝ) else 0, ?_⟩
      ext i
      fin_cases i <;> simp [T]
    · intro h
      have h0 := congrFun h 0
      norm_num at h0

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.preimage_subspace_dimension_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preimage_subspace_dimension_formula

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.preimage_subspace_dimension_formula_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preimage_subspace_dimension_formula_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
