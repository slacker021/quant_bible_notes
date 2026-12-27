-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.FundamentalTheoremOfLinearMaps

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 2
# Target: Proposition 1 & Proposition 2: Nullity and Rank Inequalities for Compositions
# Markdown Proof: [[Proof of Nullity and Rank Inequalities for Compositions]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3B
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `F` (generalizing both `ℝ` and `ℂ`). Additional Lean-only technical
  typeclasses: `[Field F]`, `[AddCommGroup U]`, `[Module F U]`, `[AddCommGroup V]`,
  `[Module F V]`, `[AddCommGroup W]`, `[Module F W]`, `[FiniteDimensional F U]`, and
  `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

-- Shared ambient spaces and canonical typeclasses only (no bundled `Prop` premises).
variable {F : Type*} [Field F]
variable {U : Type*} [AddCommGroup U] [Module F U]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

section Proposition1

/--
Establishes the nullity inequality for compositions of linear maps:
for `T : U →ₗ[F] V` and `S : V →ₗ[F] W` with `U` and `V` finite-dimensional,
`finrank F (ker (S ∘ T)) ≤ finrank F (ker S) + finrank F (ker T)`.
-/
theorem nullity_comp_le_add_nullity
    [FiniteDimensional F U]
    [FiniteDimensional F V]
    (T : U →ₗ[F] V)
    (S : V →ₗ[F] W) :
    Module.finrank F (LinearMap.ker (S.comp T)) ≤
      Module.finrank F (LinearMap.ker S) + Module.finrank F (LinearMap.ker T) := by
  -- Milestone 1: Restrict `T` to a linear map `f : ker (S.comp T) →ₗ[F] ker S`.
  let f : LinearMap.ker (S.comp T) →ₗ[F] LinearMap.ker S :=
    { toFun := fun u => ⟨T u.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp u.property)⟩
      map_add' := fun u₁ u₂ => Subtype.ext (T.map_add u₁.val u₂.val)
      map_smul' := fun c u => Subtype.ext (T.map_smul c u.val) }
  -- Milestone 2: Identify `ker f` linearly with `ker T`.
  let e_ker : LinearMap.ker f ≃ₗ[F] LinearMap.ker T :=
    { toFun := fun u =>
        ⟨u.val.val, by
          have hu : f u.val = 0 := LinearMap.mem_ker.mp u.property
          have hTu : T u.val.val = 0 := congrArg Subtype.val hu
          exact LinearMap.mem_ker.mpr hTu⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u =>
        ⟨⟨u.val, by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp u.property,
              map_zero]⟩,
          LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp u.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_ker_eq : Module.finrank F (LinearMap.ker f) = Module.finrank F (LinearMap.ker T) :=
    e_ker.finrank_eq
  -- Milestone 3: Bound `finrank (range f)` by `finrank (ker S)` via monotonicity.
  have h_range_le : Module.finrank F (LinearMap.range f) ≤ Module.finrank F (LinearMap.ker S) :=
    Submodule.finrank_le (LinearMap.range f)
  -- Milestone 4: Apply the Fundamental Theorem of Linear Maps to `f`.
  have h_rank_nullity :
      Module.finrank F (LinearMap.ker (S.comp T)) =
        Module.finrank F (LinearMap.ker f) + Module.finrank F (LinearMap.range f) :=
    fundamental_theorem_of_linear_maps f
  calc
    Module.finrank F (LinearMap.ker (S.comp T))
        = Module.finrank F (LinearMap.ker f) + Module.finrank F (LinearMap.range f) :=
          h_rank_nullity
    _ = Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.range f) := by
          rw [h_ker_eq]
    _ ≤ Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.ker S) :=
          Nat.add_le_add_left h_range_le _
    _ = Module.finrank F (LinearMap.ker S) + Module.finrank F (LinearMap.ker T) :=
          Nat.add_comm _ _

end Proposition1

section Proposition2

/--
Establishes the rank inequality for compositions of linear maps:
for `T : U →ₗ[F] V` and `S : V →ₗ[F] W` with `U` and `V` finite-dimensional,
`finrank F (range (S ∘ T)) ≤ min (finrank F (range S)) (finrank F (range T))`.
-/
theorem rank_comp_le_min_rank
    [FiniteDimensional F U]
    [FiniteDimensional F V]
    (T : U →ₗ[F] V)
    (S : V →ₗ[F] W) :
    Module.finrank F (LinearMap.range (S.comp T)) ≤
      min (Module.finrank F (LinearMap.range S)) (Module.finrank F (LinearMap.range T)) := by
  -- Milestone 1: Upper bound by `finrank F (range S)` via `range (S.comp T) ≤ range S`.
  have h_range_sub : LinearMap.range (S.comp T) ≤ LinearMap.range S := by
    rintro w ⟨u, rfl⟩
    exact ⟨T u, rfl⟩
  have h_le_S :
      Module.finrank F (LinearMap.range (S.comp T)) ≤ Module.finrank F (LinearMap.range S) :=
    Submodule.finrank_mono h_range_sub
  -- Milestone 2: Upper bound by `finrank F (range T)` via `ker T ≤ ker (S.comp T)` and rank-nullity.
  have h_ker_sub : LinearMap.ker T ≤ LinearMap.ker (S.comp T) := by
    intro u hu
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero]
  have h_ker_le :
      Module.finrank F (LinearMap.ker T) ≤ Module.finrank F (LinearMap.ker (S.comp T)) :=
    Submodule.finrank_mono h_ker_sub
  have h_rn_T :
      Module.finrank F U =
        Module.finrank F (LinearMap.ker T) + Module.finrank F (LinearMap.range T) :=
    fundamental_theorem_of_linear_maps T
  have h_rn_ST :
      Module.finrank F U =
        Module.finrank F (LinearMap.ker (S.comp T)) +
          Module.finrank F (LinearMap.range (S.comp T)) :=
    fundamental_theorem_of_linear_maps (S.comp T)
  have h_le_T :
      Module.finrank F (LinearMap.range (S.comp T)) ≤ Module.finrank F (LinearMap.range T) := by
    omega
  exact le_min h_le_S h_le_T

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `nullity_comp_le_add_nullity` and `rank_comp_le_min_rank`
are jointly satisfiable by the non-degenerate maps
`T(x₀, x₁, x₂) = (x₀, x₁, 0)` on `ℝ³` and `S(y₀, y₁, y₂) = (y₀, 0)` from `ℝ³` to `ℝ²`.
-/
lemma nullity_and_rank_inequalities_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (S : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      (∃ u : Fin 3 → ℝ, T u ≠ 0) ∧
      (∃ v : Fin 3 → ℝ, S v ≠ 0) ∧
      (∃ u : Fin 3 → ℝ, (S.comp T) u ≠ 0) ∧
      Module.finrank ℝ (LinearMap.ker (S.comp T)) ≤
        Module.finrank ℝ (LinearMap.ker S) + Module.finrank ℝ (LinearMap.ker T) ∧
      Module.finrank ℝ (LinearMap.range (S.comp T)) ≤
        min (Module.finrank ℝ (LinearMap.range S)) (Module.finrank ℝ (LinearMap.range T)) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x i => if i = 2 then 0 else x i
      map_add' := fun x y => by ext i; by_cases h : i = 2 <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i = 2 <;> simp [h] }
  let S : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y i => if i = 0 then y 0 else 0
      map_add' := fun y z => by ext i; by_cases h : i = 0 <;> simp [h]
      map_smul' := fun c y => by ext i; by_cases h : i = 0 <;> simp [h] }
  refine ⟨T, S, ?_, ?_, ?_, nullity_comp_le_add_nullity T S, rank_comp_le_min_rank T S⟩
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    intro h
    have h0 := congrFun h 0
    simp [T] at h0
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    intro h
    have h0 := congrFun h 0
    simp [S] at h0
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    intro h
    have h0 := congrFun h 0
    simp [S, T] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.nullity_comp_le_add_nullity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nullity_comp_le_add_nullity

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.rank_comp_le_min_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_comp_le_min_rank

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.nullity_and_rank_inequalities_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nullity_and_rank_inequalities_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
