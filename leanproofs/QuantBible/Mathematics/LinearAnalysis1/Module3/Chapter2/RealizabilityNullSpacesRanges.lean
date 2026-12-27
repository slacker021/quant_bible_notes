-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.FundamentalTheoremOfLinearMaps

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 2
# Target: Proposition 1 & Proposition 2: Realizability of Prescribed Null Spaces and Ranges
# Markdown Proof: [[Proof of Realizability of Prescribed Null Spaces and Ranges]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3B
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `F` (generalizing both `ℝ` and `ℂ`). Additional Lean-only technical
  typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, `[AddCommGroup W]`,
  `[Module F W]`, `[FiniteDimensional F V]`, `[FiniteDimensional F W]` (in Proposition 1), and
  `[FiniteDimensional F Y]` (in Proposition 2).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

-- Shared ambient spaces and canonical typeclasses only (no bundled `Prop` premises).
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

section Proposition1

-- Zone 5: Primary Target Theorem (Proposition 1)
/--
Proposition 1 (Realizability of Prescribed Null Spaces):
Let `V` and `W` be finite-dimensional vector spaces over `F`, and let `U` be a subspace of `V`.
There exists a linear map `T : V →ₗ[F] W` with `ker T = U` if and only if
`finrank F V - finrank F W ≤ finrank F U`.
-/
theorem realizability_of_prescribed_null_space
    [FiniteDimensional F V]
    [FiniteDimensional F W]
    (U : Submodule F V) :
    (∃ T : V →ₗ[F] W, LinearMap.ker T = U) ↔
      Module.finrank F V - Module.finrank F W ≤ Module.finrank F U := by
  constructor
  · rintro ⟨T, hT⟩
    -- Milestone 1: Apply the Fundamental Theorem of Linear Maps.
    have h_rank_nullity :
        Module.finrank F V =
          Module.finrank F U + Module.finrank F (LinearMap.range T) := by
      have h := fundamental_theorem_of_linear_maps T
      rw [hT] at h
      exact h
    -- Milestone 2: Bound `finrank (range T)` by `finrank W` via monotonicity.
    have h_range_le : Module.finrank F (LinearMap.range T) ≤ Module.finrank F W :=
      Submodule.finrank_le (LinearMap.range T)
    omega
  · intro h_dim
    -- Milestone 1: Choose a direct-sum complement `U'` of `U` in `V`.
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    have h_sum_eq : Module.finrank F U + Module.finrank F U' = Module.finrank F V := by
      have h := (Submodule.prodEquivOfIsCompl U U' hU').finrank_eq
      rw [Module.finrank_prod] at h
      exact h
    have h_le : Module.finrank F U' ≤ Module.finrank F W := by omega
    -- Milestone 2: Construct an injective linear map `g : U' →ₗ[F] W` from finite bases.
    let bU' := Module.finBasis F U'
    let bW := Module.finBasis F W
    let emb : Fin (Module.finrank F U') ↪ Fin (Module.finrank F W) :=
      ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h_le⟩,
       fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let g : U' →ₗ[F] W := bU'.constr F (fun i => bW (emb i))
    have h_g_inj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have h_repr : x = ∑ i, bU'.repr x i • bU' i := (bU'.sum_repr x).symm
      rw [h_repr, map_sum] at hx
      simp only [map_smul, g, Module.Basis.constr_basis] at hx
      have h_li : LinearIndependent F (fun i => bW (emb i)) :=
        bW.linearIndependent.comp emb emb.injective
      have h_coeff : ∀ i, bU'.repr x i = 0 :=
        Fintype.linearIndependent_iff.mp h_li (fun i => bU'.repr x i) hx
      rw [h_repr]
      simp [h_coeff]
    -- Milestone 3: Compose `g` with the projection onto `U'` along `U`.
    let p : V →ₗ[F] U' := Submodule.projectionOnto U' U hU'.symm
    let T : V →ₗ[F] W := g.comp p
    refine ⟨T, ?_⟩
    ext v
    simp only [LinearMap.mem_ker, T, LinearMap.comp_apply]
    constructor
    · intro hv
      have h_pv : p v = 0 := h_g_inj (by simpa using hv)
      rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto] at h_pv
      exact h_pv
    · intro hv
      have h_pv : p v = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
        exact hv
      simp [h_pv]

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Proposition 2)
/--
Proposition 2 (Realizability of Prescribed Null Spaces and Ranges):
Let `V` be a finite-dimensional vector space over `F`, `W` a vector space over `F`,
`X` a subspace of `V`, and `Y` a finite-dimensional subspace of `W`.
There exists a linear map `T : V →ₗ[F] W` with `ker T = X` and `range T = Y` if and only if
`finrank F X + finrank F Y = finrank F V`.
-/
theorem realizability_of_prescribed_null_space_and_range
    [FiniteDimensional F V]
    (X : Submodule F V)
    (Y : Submodule F W)
    [FiniteDimensional F Y] :
    (∃ T : V →ₗ[F] W, LinearMap.ker T = X ∧ LinearMap.range T = Y) ↔
      Module.finrank F X + Module.finrank F Y = Module.finrank F V := by
  constructor
  · rintro ⟨T, hX, hY⟩
    have h := fundamental_theorem_of_linear_maps T
    rw [hX, hY] at h
    exact h.symm
  · intro h_dim
    -- Milestone 1: Choose a direct-sum complement `X'` of `X` in `V`.
    obtain ⟨X', hX'⟩ := Submodule.exists_isCompl X
    have h_sum_eq : Module.finrank F X + Module.finrank F X' = Module.finrank F V := by
      have h := (Submodule.prodEquivOfIsCompl X X' hX').finrank_eq
      rw [Module.finrank_prod] at h
      exact h
    have h_eq : Module.finrank F X' = Module.finrank F Y := by omega
    -- Milestone 2: Identify `X'` linearly with `Y`.
    let e : X' ≃ₗ[F] Y := LinearEquiv.ofFinrankEq X' Y h_eq
    -- Milestone 3: Compose the inclusion of `Y`, `e`, and the projection onto `X'` along `X`.
    let p : V →ₗ[F] X' := Submodule.projectionOnto X' X hX'.symm
    let T : V →ₗ[F] W := Y.subtype.comp (e.toLinearMap.comp p)
    refine ⟨T, ?_, ?_⟩
    · ext v
      simp only [LinearMap.mem_ker, T, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.coe_eq_zero]
      constructor
      · intro hv
        have h_pv : p v = 0 := e.injective (by simpa using hv)
        rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto] at h_pv
        exact h_pv
      · intro hv
        have h_pv : p v = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
          exact hv
        simp [h_pv]
    · ext w
      simp only [LinearMap.mem_range, T, LinearMap.comp_apply, Submodule.coe_subtype]
      constructor
      · rintro ⟨v, rfl⟩
        exact (e (p v)).property
      · intro hw
        let x' : X' := e.symm ⟨w, hw⟩
        refine ⟨x'.val, ?_⟩
        have h_px : p x'.val = x' :=
          Submodule.projectionOnto_apply_left hX'.symm x'
        simp [h_px, x']

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of both `realizability_of_prescribed_null_space` and
`realizability_of_prescribed_null_space_and_range` are jointly satisfiable by the
projection `T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` sending `(x₀, x₁, x₂)` to `(x₀, x₁)`
with `U = X = span {e₂}` and `Y = ⊤`.
-/
lemma realizability_null_spaces_ranges_witness :
    ∃ (U : Submodule ℝ (Fin 3 → ℝ)) (Y : Submodule ℝ (Fin 2 → ℝ))
      (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      LinearMap.ker T = U ∧
      LinearMap.range T = Y ∧
      Module.finrank ℝ (Fin 3 → ℝ) - Module.finrank ℝ (Fin 2 → ℝ) ≤ Module.finrank ℝ U ∧
      Module.finrank ℝ U + Module.finrank ℝ Y = Module.finrank ℝ (Fin 3 → ℝ) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => x ⟨i.val, Nat.lt_trans i.isLt (by norm_num)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearMap.ker T, LinearMap.range T, T, rfl, rfl, ?_, ?_⟩
  · have h := (realizability_of_prescribed_null_space (LinearMap.ker T)).mp ⟨T, rfl⟩
    exact h
  · have h :=
      (realizability_of_prescribed_null_space_and_range
        (LinearMap.ker T) (LinearMap.range T)).mp ⟨T, rfl, rfl⟩
    exact h

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.realizability_of_prescribed_null_space' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realizability_of_prescribed_null_space

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.realizability_of_prescribed_null_space_and_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realizability_of_prescribed_null_space_and_range

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.realizability_null_spaces_ranges_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realizability_null_spaces_ranges_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
