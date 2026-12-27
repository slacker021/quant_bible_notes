-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DimensionOfAnnihilator

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 6
# Target: Null Space and Nullity of the Dual Map
# Markdown Proof: [[Proof of Null Space and Nullity of the Dual Map]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown states the result over `𝔽 ∈ {ℝ, ℂ}`; the formalization generalizes
  to an arbitrary `[Field 𝔽]` without extra hypotheses. Additional Lean-only technical
  typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`,
  and (in Proposition 2) `[FiniteDimensional 𝔽 V]`, `[FiniteDimensional 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]

-- Zone 3: Proposition 1 (Arbitrary Vector Spaces)
section Proposition1

/--
Boundary case `T = 0`: the range of `0` is `{0}`, its annihilator is the entire dual
space `W'`, and the kernel of `0'` is `W'`.
-/
theorem ker_dualMap_zero :
    LinearMap.ker (0 : V →ₗ[𝔽] W).dualMap = ⊤ ∧
      (LinearMap.range (0 : V →ₗ[𝔽] W)).dualAnnihilator = ⊤ := by
  have h_ker : LinearMap.ker (0 : V →ₗ[𝔽] W).dualMap = ⊤ := by
    ext φ
    simp [LinearMap.ext_iff, LinearMap.dualMap_apply]
  have h_ann : (LinearMap.range (0 : V →ₗ[𝔽] W)).dualAnnihilator = ⊤ := by
    ext φ
    simp [Submodule.mem_dualAnnihilator]
  exact ⟨h_ker, h_ann⟩

/--
Proposition 1: For any linear map `T : V →ₗ[𝔽] W` between arbitrary vector spaces over
a field `𝔽`, `null T' = (range T)⁰`.
-/
theorem ker_dualMap_eq_dualAnnihilator_range (T : V →ₗ[𝔽] W) :
    LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator := by
  ext φ
  constructor
  · -- Inclusion `null T' ⊆ (range T)⁰`
    intro hφ
    rw [LinearMap.mem_ker] at hφ
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rcases hw with ⟨v, rfl⟩
    have h_eval : (T.dualMap φ) v = 0 := LinearMap.congr_fun hφ v
    simpa [LinearMap.dualMap_apply] using h_eval
  · -- Inclusion `(range T)⁰ ⊆ null T'`
    intro hφ
    rw [LinearMap.mem_ker]
    ext v
    have h_mem : T v ∈ LinearMap.range T := ⟨v, rfl⟩
    have h_eval : φ (T v) = 0 := (Submodule.mem_dualAnnihilator _).mp hφ (T v) h_mem
    simpa [LinearMap.dualMap_apply] using h_eval

end Proposition1

-- Zone 4: Proposition 2 (Finite-Dimensional Vector Spaces)
section Proposition2

/--
Proposition 2 (additive form, avoiding truncated subtraction on `ℕ`): for a linear map
`T : V →ₗ[𝔽] W` between finite-dimensional vector spaces over a field `𝔽`,
`dim null T' + dim V = dim null T + dim W`.
-/
theorem finrank_ker_dualMap_add_finrank
    [FiniteDimensional 𝔽 V]
    [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    Module.finrank 𝔽 (LinearMap.ker T.dualMap) + Module.finrank 𝔽 V =
      Module.finrank 𝔽 (LinearMap.ker T) + Module.finrank 𝔽 W := by
  have h_eq : LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator :=
    ker_dualMap_eq_dualAnnihilator_range T
  have h_ann : Module.finrank 𝔽 (LinearMap.range T).dualAnnihilator =
      Module.finrank 𝔽 W - Module.finrank 𝔽 (LinearMap.range T) :=
    finrank_dualAnnihilator_eq_sub (LinearMap.range T)
  have h_rn : Module.finrank 𝔽 (LinearMap.range T) + Module.finrank 𝔽 (LinearMap.ker T) =
      Module.finrank 𝔽 V :=
    LinearMap.finrank_range_add_finrank_ker T
  have h_le : Module.finrank 𝔽 (LinearMap.range T) ≤ Module.finrank 𝔽 W :=
    Submodule.finrank_le (LinearMap.range T)
  rw [h_eq, h_ann]
  omega

/--
Proposition 2 (subtraction form matching the Markdown statement): for a linear map
`T : V →ₗ[𝔽] W` between finite-dimensional vector spaces over a field `𝔽`,
`dim null T' = dim null T + dim W - dim V`.
-/
theorem finrank_ker_dualMap
    [FiniteDimensional 𝔽 V]
    [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    Module.finrank 𝔽 (LinearMap.ker T.dualMap) =
      Module.finrank 𝔽 (LinearMap.ker T) + Module.finrank 𝔽 W - Module.finrank 𝔽 V := by
  have h_add := finrank_ker_dualMap_add_finrank T
  omega

end Proposition2

-- Zone 5: Non-Degenerate Witness
/--
Explicit non-degenerate witness on `V = 𝔽²` and `W = 𝔽³` with `T(x₁, x₂) = (x₁, x₂, 0)`
and `φ₃(x₁, x₂, x₃) = x₃`: verifies `null T' = (range T)⁰`, `φ₃ ∈ null T'`,
`dim null T = 0`, `dim null T' = 1`, and `dim null T' = dim null T + dim W - dim V`.
-/
theorem null_space_nullity_dual_map_witness :
    let T : (Fin 2 → 𝔽) →ₗ[𝔽] (Fin 3 → 𝔽) :=
      { toFun := fun x => ![x 0, x 1, 0]
        map_add' := fun x y => by
          funext i
          fin_cases i <;> simp
        map_smul' := fun c x => by
          funext i
          fin_cases i <;> simp }
    let φ₃ : (Fin 3 → 𝔽) →ₗ[𝔽] 𝔽 := LinearMap.proj 2
    LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator ∧
      φ₃ ∈ LinearMap.ker T.dualMap ∧
      Module.finrank 𝔽 (LinearMap.ker T) = 0 ∧
      Module.finrank 𝔽 (LinearMap.ker T.dualMap) = 1 ∧
      Module.finrank 𝔽 (LinearMap.ker T.dualMap) =
        Module.finrank 𝔽 (LinearMap.ker T) +
          Module.finrank 𝔽 (Fin 3 → 𝔽) - Module.finrank 𝔽 (Fin 2 → 𝔽) := by
  intro T φ₃
  have h_eq : LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator :=
    ker_dualMap_eq_dualAnnihilator_range T
  have h_phi : φ₃ ∈ LinearMap.ker T.dualMap := by
    rw [LinearMap.mem_ker]
    ext x
    simp [T, φ₃, LinearMap.dualMap_apply]
  have h_ker_bot : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    funext i
    fin_cases i
    · have h0 := congr_fun hx 0
      simpa [T] using h0
    · have h1 := congr_fun hx 1
      simpa [T] using h1
  have h_dim_ker : Module.finrank 𝔽 (LinearMap.ker T) = 0 := by
    rw [h_ker_bot, finrank_bot]
  have h_dim_dual : Module.finrank 𝔽 (LinearMap.ker T.dualMap) = 1 := by
    have h_formula := finrank_ker_dualMap T
    simp [h_dim_ker] at h_formula
    exact h_formula
  have h_formula := finrank_ker_dualMap T
  exact ⟨h_eq, h_phi, h_dim_ker, h_dim_dual, h_formula⟩

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
