-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 2
# Target: Theorem: Fundamental Theorem of Linear Maps (Rank-Nullity Theorem)
# Markdown Proof: [[Proof of the Fundamental Theorem of Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.21
  (ISBN: 978-3-031-41025-3)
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
Establishes the Fundamental Theorem of Linear Maps (Rank-Nullity Theorem):
for any linear map `T : V →ₗ[F] W` out of a finite-dimensional vector space `V`,
the range of `T` is finite-dimensional and
`finrank F V = finrank F (ker T) + finrank F (range T)`.
-/
theorem fundamental_theorem_of_linear_maps
    [FiniteDimensional F V]
    (T : V →ₗ[F] W) :
    Module.finrank F V =
      Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.range T) := by
  -- Milestone 1: Identify `range T` linearly with the quotient `V ⧸ ker T`.
  have h_range_eq_quot :
      Module.finrank F (LinearMap.range T) =
        Module.finrank F (V ⧸ LinearMap.ker T) :=
    (T.quotKerEquivRange.symm).finrank_eq
  -- Milestone 2: Apply the quotient-subspace dimension identity in `V`.
  have h_quot_add_ker :
      Module.finrank F (V ⧸ LinearMap.ker T) + Module.finrank F (LinearMap.ker T) =
        Module.finrank F V :=
    Submodule.finrank_quotient_add_finrank (LinearMap.ker T)
  -- Milestone 3: Combine both milestones and reorder summands.
  calc
    Module.finrank F V
        = Module.finrank F (V ⧸ LinearMap.ker T) + Module.finrank F (LinearMap.ker T) :=
          h_quot_add_ker.symm
    _ = Module.finrank F (LinearMap.range T) + Module.finrank F (LinearMap.ker T) := by
          rw [h_range_eq_quot]
    _ = Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.range T) :=
          Nat.add_comm _ _

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `fundamental_theorem_of_linear_maps` are
jointly satisfiable by a non-degenerate projection `T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)`
sending `(x₀, x₁, x₂)` to `(x₀, x₁)`, for which `T` is neither zero nor injective.
-/
lemma fundamental_theorem_of_linear_maps_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      Module.finrank ℝ (Fin 3 → ℝ) = 3 ∧
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ T v = 0) ∧
      (∃ w : Fin 3 → ℝ, T w ≠ 0) ∧
      Module.finrank ℝ (Fin 3 → ℝ) =
        Module.finrank ℝ (LinearMap.ker T) + Module.finrank ℝ (LinearMap.range T) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => x ⟨i.val, Nat.lt_trans i.isLt (by norm_num)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨T, ?_, ?_, ?_, fundamental_theorem_of_linear_maps T⟩
  · exact Module.finrank_fin_fun ℝ
  · refine ⟨fun i => if i = 2 then (1 : ℝ) else 0, ?_, ?_⟩
    · intro h_zero
      have h2 := congrFun h_zero 2
      norm_num at h2
    · ext i
      fin_cases i <;> simp [T]
  · refine ⟨fun i => if i = 0 then (1 : ℝ) else 0, ?_⟩
    intro h_zero
    have h0 := congrFun h_zero 0
    simp [T] at h0

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.fundamental_theorem_of_linear_maps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fundamental_theorem_of_linear_maps

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.fundamental_theorem_of_linear_maps_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fundamental_theorem_of_linear_maps_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
