-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 6
# Target: Range and Rank of the Dual Map
# Markdown Proof: [[Proof of Range and Rank of the Dual Map]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown states the result over `𝔽 ∈ {ℝ, ℂ}`; the formalization generalizes
  to an arbitrary `[Field 𝔽]` without extra hypotheses. Additional Lean-only technical
  typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`,
  and (for Part (a) and Part (b)(2)) `[FiniteDimensional 𝔽 V]`, `[FiniteDimensional 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]

-- Zone 3: Part (b), Item 1 (Holds Without Finite-Dimensionality)
/--
Part (b), item 1: for any linear map `T : V →ₗ[𝔽] W` (without finite-dimensionality),
`range T' ⊆ (null T)⁰`.
-/
theorem range_dualMap_le_dualAnnihilator_ker (T : V →ₗ[𝔽] W) :
    LinearMap.range T.dualMap ≤ (LinearMap.ker T).dualAnnihilator := by
  rintro φ ⟨ψ, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  simp [LinearMap.dualMap_apply, hv]

-- Zone 4: Primary Target Theorems
/--
Part (a): for finite-dimensional vector spaces `V` and `W` over a field `𝔽` and a
linear map `T : V →ₗ[𝔽] W`, `dim (range T') = dim (range T)`.
-/
theorem finrank_range_dualMap_eq_finrank_range
    [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W] (T : V →ₗ[𝔽] W) :
    Module.finrank 𝔽 (LinearMap.range T.dualMap) = Module.finrank 𝔽 (LinearMap.range T) := by
  have h_rn := LinearMap.finrank_range_add_finrank_ker T.dualMap
  have h_ker : LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator :=
    LinearMap.ker_dualMap_eq_dualAnnihilator_range T
  have h_ann : Module.finrank 𝔽 (LinearMap.range T) +
      Module.finrank 𝔽 (LinearMap.range T).dualAnnihilator = Module.finrank 𝔽 W :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range T)
  rw [h_ker, Subspace.dual_finrank_eq] at h_rn
  omega

/--
Part (b): for finite-dimensional vector spaces `V` and `W` over a field `𝔽` and a
linear map `T : V →ₗ[𝔽] W`, `range T' = (null T)⁰`.
-/
theorem range_dualMap_eq_dualAnnihilator_ker
    [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W] (T : V →ₗ[𝔽] W) :
    LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator := by
  have h_le : LinearMap.range T.dualMap ≤ (LinearMap.ker T).dualAnnihilator :=
    range_dualMap_le_dualAnnihilator_ker T
  have h_rank : Module.finrank 𝔽 (LinearMap.range T.dualMap) =
      Module.finrank 𝔽 (LinearMap.range T) :=
    finrank_range_dualMap_eq_finrank_range T
  have h_rn_T := LinearMap.finrank_range_add_finrank_ker T
  have h_ann_ker : Module.finrank 𝔽 (LinearMap.ker T) +
      Module.finrank 𝔽 (LinearMap.ker T).dualAnnihilator = Module.finrank 𝔽 V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker T)
  have h_finrank_eq : Module.finrank 𝔽 (LinearMap.range T.dualMap) =
      Module.finrank 𝔽 (LinearMap.ker T).dualAnnihilator := by
    omega
  exact Submodule.eq_of_le_of_finrank_eq h_le h_finrank_eq

/--
Combined statement of Range and Rank of the Dual Map:
(a) `dim (range T') = dim (range T)`, and
(b) `range T' = (null T)⁰`.
-/
theorem range_and_rank_dualMap
    [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W] (T : V →ₗ[𝔽] W) :
    Module.finrank 𝔽 (LinearMap.range T.dualMap) = Module.finrank 𝔽 (LinearMap.range T) ∧
      LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator :=
  ⟨finrank_range_dualMap_eq_finrank_range T, range_dualMap_eq_dualAnnihilator_ker T⟩

-- Zone 5: Boundary Case
/--
Boundary case `T = 0`: `range T' = {0} = (null T)⁰` and `dim (range T') = 0 = dim (range T)`.
-/
theorem range_and_rank_dualMap_zero :
    let T : V →ₗ[𝔽] W := 0
    Module.finrank 𝔽 (LinearMap.range T.dualMap) = 0 ∧
      Module.finrank 𝔽 (LinearMap.range T) = 0 ∧
      LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator := by
  dsimp only
  have h_dual_zero : (0 : V →ₗ[𝔽] W).dualMap = 0 := by
    ext ψ v
    simp [LinearMap.dualMap_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [h_dual_zero, LinearMap.range_zero, finrank_bot]
  · rw [LinearMap.range_zero, finrank_bot]
  · rw [h_dual_zero, LinearMap.range_zero, LinearMap.ker_zero]
    ext φ
    simp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy using `V = ℝ³` (`Fin 3 → ℝ`), `W = ℝ²` (`Fin 2 → ℝ`),
and `T(x₀, x₁, x₂) = (x₀, 0)`, verifying `dim (range T') = dim (range T)` and
`range T' = (null T)⁰` simultaneously.
-/
lemma range_and_rank_dualMap_witness_fin3_fin2 :
    let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => ![x 0, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun c x => by ext i; fin_cases i <;> simp }
    Module.finrank ℝ (LinearMap.range T.dualMap) = Module.finrank ℝ (LinearMap.range T) ∧
      LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator := by
  dsimp only
  set T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  exact range_and_rank_dualMap T

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
