-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.BoundaryCharacterizationsAnnihilator

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6
# Target: Duality Between Injectivity and Dual Surjectivity
# Markdown Proof: [[Proof of Duality Between Injectivity and Dual Surjectivity]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`, `[FiniteDimensional 𝔽 W]`.
  We work over a general field `𝔽` (covering both `ℝ` and `ℂ`), using `T.dualMap` for the dual
  map `T'`, `LinearMap.ker T` for `null T`, `LinearMap.range T.dualMap` for `range T'`, and
  `Submodule.dualAnnihilator` for the annihilator.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Duality between injectivity and dual surjectivity: for finite-dimensional vector spaces `V` and `W`
over a field `𝔽` and a linear map `T : V →ₗ[𝔽] W`, `T` is injective if and only if its dual map
`T.dualMap : Module.Dual 𝔽 W →ₗ[𝔽] Module.Dual 𝔽 V` is surjective.
-/
theorem injective_iff_dualMap_surjective
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    Function.Injective T ↔ Function.Surjective T.dualMap := by
  -- Step 3: range T' = (null T)^0.
  have h_range : LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator :=
    LinearMap.range_dualMap_eq_dualAnnihilator_ker T
  -- Chain steps (1)-(4) matching the Markdown proof.
  calc
    Function.Injective T
        ↔ LinearMap.ker T = ⊥ :=
          LinearMap.ker_eq_bot.symm
    _ ↔ (LinearMap.ker T).dualAnnihilator = ⊤ :=
          (dual_annihilator_eq_top_iff_eq_bot (LinearMap.ker T)).symm
    _ ↔ LinearMap.range T.dualMap = ⊤ := by
          rw [h_range]
    _ ↔ Function.Surjective T.dualMap :=
          LinearMap.range_eq_top

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy using `V = ℝ²` (`Fin 2 → ℝ`), `W = ℝ³` (`Fin 3 → ℝ`),
and the inclusion `T(x₀, x₁) = (x₀, x₁, 0)`:
`T` is injective and `T.dualMap` is surjective.
-/
lemma injective_iff_dualMap_surjective_witness :
    let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun x => ![x 0, x 1, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun c x => by ext i; fin_cases i <;> simp }
    Function.Injective T ∧ Function.Surjective T.dualMap := by
  dsimp only
  set T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 0, x 1, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have h_inj : Function.Injective T := by
    intro x y hxy
    ext i
    fin_cases i
    · have h0 := congr_fun hxy 0
      simpa [T] using h0
    · have h1 := congr_fun hxy 1
      simpa [T] using h1
  exact ⟨h_inj, (injective_iff_dualMap_surjective T).mp h_inj⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.injective_iff_dualMap_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_iff_dualMap_surjective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.injective_iff_dualMap_surjective_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_iff_dualMap_surjective_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
