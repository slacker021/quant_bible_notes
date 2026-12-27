-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 6
# Target: Annihilator of a Subset Is a Subspace of the Dual Space
# Markdown Proof: [[Proof that the Annihilator Is a Subspace]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3.F
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown states the result over `𝔽 ∈ {ℝ, ℂ}`; the formalization generalizes
  to an arbitrary `[Field 𝔽]` without extra hypotheses. Additional Lean-only technical
  typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

-- Zone 3: Definition
/--
The annihilator `U⁰` of a subset `U ⊆ V`, defined as the set of all linear
functionals `φ : V →ₗ[𝔽] 𝔽` that vanish on every element of `U`.
-/
def annihilatorSet (U : Set V) : Set (V →ₗ[𝔽] 𝔽) :=
  { φ | ∀ u ∈ U, φ u = 0 }

-- Zone 4: Primary Target Theorem
/--
Verifies the subspace criterion for the annihilator `U⁰` of an arbitrary subset
`U ⊆ V` of an arbitrary (not necessarily finite-dimensional) vector space `V`,
yielding a `Submodule 𝔽 (V →ₗ[𝔽] 𝔽)` whose carrier is `annihilatorSet U`.
-/
def annihilatorSubmodule (U : Set V) : Submodule 𝔽 (V →ₗ[𝔽] 𝔽) where
  carrier := annihilatorSet U
  zero_mem' := by
    intro u _
    rfl
  add_mem' := by
    intro φ ψ hφ hψ u hu
    calc
      (φ + ψ) u = φ u + ψ u := rfl
      _ = 0 + 0 := by rw [hφ u hu, hψ u hu]
      _ = 0 := add_zero 0
  smul_mem' := by
    intro c φ hφ u hu
    calc
      (c • φ) u = c * φ u := rfl
      _ = c * 0 := by rw [hφ u hu]
      _ = 0 := mul_zero c

/--
States explicitly that `annihilatorSet U` is the carrier of a subspace of the
dual space `V →ₗ[𝔽] 𝔽`.
-/
theorem annihilator_is_subspace (U : Set V) :
    ∃ W : Submodule 𝔽 (V →ₗ[𝔽] 𝔽), (W : Set (V →ₗ[𝔽] 𝔽)) = annihilatorSet U :=
  ⟨annihilatorSubmodule U, rfl⟩

-- Zone 5: Boundary Cases
/--
Boundary case `U = ∅`: every functional satisfies the condition vacuously, so
`∅⁰ = V'`.
-/
theorem annihilator_empty :
    (annihilatorSubmodule (𝔽 := 𝔽) (V := V) ∅) = ⊤ := by
  ext φ
  simp [annihilatorSubmodule, annihilatorSet]

/--
Boundary case `U = {0}`: every linear functional maps `0` to `0`, so `{0}⁰ = V'`.
-/
theorem annihilator_singleton_zero :
    (annihilatorSubmodule (𝔽 := 𝔽) (V := V) {0}) = ⊤ := by
  ext φ
  simp [annihilatorSubmodule, annihilatorSet]

/--
Boundary case `U = V`: the only functional vanishing on all of `V` is the zero
functional, so `V⁰ = {0}`.
-/
theorem annihilator_univ :
    (annihilatorSubmodule (𝔽 := 𝔽) (V := V) Set.univ) = ⊥ := by
  ext φ
  constructor
  · intro h
    ext v
    exact h v (Set.mem_univ v)
  · intro h
    simp only [Submodule.mem_bot] at h
    subst h
    intro v _
    rfl

-- Zone 6: Non-Degenerate Witness
/--
Explicit witness on `V = 𝔽³` with `U = {(1, 0, 0), (0, 1, 0)}`, where the third
coordinate functional `φ₃(x₁, x₂, x₃) = x₃` belongs to `U⁰` and `U⁰ = 𝔽 · φ₃`.
-/
theorem annihilator_witness_fin3 :
    let U : Set (Fin 3 → 𝔽) := {![1, 0, 0], ![0, 1, 0]}
    let φ₃ : (Fin 3 → 𝔽) →ₗ[𝔽] 𝔽 := LinearMap.proj 2
    φ₃ ∈ annihilatorSubmodule U ∧
      ∀ φ : (Fin 3 → 𝔽) →ₗ[𝔽] 𝔽,
        φ ∈ annihilatorSubmodule U ↔ ∃ c : 𝔽, φ = c • φ₃ := by
  intro U φ₃
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases hu with rfl | rfl <;> rfl
  · intro φ
    constructor
    · intro hφ
      refine ⟨φ ![0, 0, 1], ?_⟩
      apply LinearMap.ext
      intro x
      have hx : x = x 0 • (![1, 0, 0] : Fin 3 → 𝔽) +
          x 1 • (![0, 1, 0] : Fin 3 → 𝔽) +
          x 2 • (![0, 0, 1] : Fin 3 → 𝔽) := by
        funext i
        fin_cases i <;> simp
      calc
        φ x = φ (x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1]) := by rw [← hx]
        _ = x 0 * φ ![1, 0, 0] + x 1 * φ ![0, 1, 0] + x 2 * φ ![0, 0, 1] := by
          rw [map_add, map_add, map_smul, map_smul, map_smul]
          rfl
        _ = x 0 * 0 + x 1 * 0 + x 2 * φ ![0, 0, 1] := by
          rw [hφ ![1, 0, 0] (by simp [U]), hφ ![0, 1, 0] (by simp [U])]
        _ = (φ ![0, 0, 1] • φ₃) x := by
          simp [φ₃, mul_comm]
    · rintro ⟨c, rfl⟩
      intro u hu
      rcases hu with rfl | rfl <;> simp [φ₃]

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
