-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.BoundaryCharacterizationsAnnihilator

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6
# Target: Duality Between Surjectivity and Dual Injectivity
# Markdown Proof: [[Proof of Duality Between Surjectivity and Dual Injectivity]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`, `[FiniteDimensional 𝔽 W]`.
  We work over a general field `𝔽` (covering both `ℝ` and `ℂ`), with `T.dualMap` as the dual map
  `T' : Module.Dual 𝔽 W →ₗ[𝔽] Module.Dual 𝔽 V`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Zone 4: Private Algebraic Helper Lemmas
/--
For a linear map `T : V →ₗ[𝔽] W`, the null space (kernel) of its dual map `T.dualMap` equals
the dual annihilator of `LinearMap.range T`.
-/
private lemma ker_dualMap_eq_range_dualAnnihilator
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator := by
  ext φ
  simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.mem_range]
  constructor
  · intro h_ker w hw
    rcases hw with ⟨v, rfl⟩
    have h_app := LinearMap.congr_fun h_ker v
    simpa [LinearMap.dualMap_apply] using h_app
  · intro h_ann
    ext v
    have h_app := h_ann (T v) ⟨v, rfl⟩
    simpa [LinearMap.dualMap_apply] using h_app

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Duality between surjectivity and dual injectivity: for a linear map `T : V →ₗ[𝔽] W` between
finite-dimensional vector spaces over a field `𝔽`, `T` is surjective if and only if its dual map
`T.dualMap` is injective.
-/
theorem surjective_iff_dualMap_injective
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    Function.Surjective T ↔ Function.Injective T.dualMap := by
  calc
    Function.Surjective T
        ↔ LinearMap.range T = ⊤ :=
          LinearMap.range_eq_top.symm
    _ ↔ (LinearMap.range T).dualAnnihilator = ⊥ :=
          (dual_annihilator_eq_bot_iff_eq_top (LinearMap.range T)).symm
    _ ↔ LinearMap.ker T.dualMap = ⊥ := by
          rw [ker_dualMap_eq_range_dualAnnihilator T]
    _ ↔ Function.Injective T.dualMap :=
          LinearMap.ker_eq_bot

/--
Boundary case 1 (zero codomain): if `Module.finrank 𝔽 W = 0`, then `T : V →ₗ[𝔽] W` is surjective
and its dual map `T.dualMap` is injective.
-/
theorem surjective_and_dualMap_injective_of_finrank_codomain_eq_zero
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) (hW : Module.finrank 𝔽 W = 0) :
    Function.Surjective T ∧ Function.Injective T.dualMap := by
  have : Subsingleton W := Module.finrank_zero_iff.mp hW
  have h_surj : Function.Surjective T := fun w => ⟨0, Subsingleton.elim (T 0) w⟩
  exact ⟨h_surj, (surjective_iff_dualMap_injective T).mp h_surj⟩

/--
Boundary case 2 (zero domain, positive-dimensional codomain): if `Module.finrank 𝔽 V = 0` and
`0 < Module.finrank 𝔽 W`, then `T : V →ₗ[𝔽] W` is not surjective and `T.dualMap` is not injective.
-/
theorem not_surjective_and_not_dualMap_injective_of_finrank_domain_eq_zero
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) (hV : Module.finrank 𝔽 V = 0) (hW : 0 < Module.finrank 𝔽 W) :
    ¬ Function.Surjective T ∧ ¬ Function.Injective T.dualMap := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hV
  have h_not_sub : ¬ Subsingleton W := by
    intro h_sub
    have h0 : Module.finrank 𝔽 W = 0 := Module.finrank_zero_iff.mpr h_sub
    omega
  have h_not_surj : ¬ Function.Surjective T := by
    intro h_surj
    apply h_not_sub
    constructor
    intro w₁ w₂
    rcases h_surj w₁ with ⟨v₁, rfl⟩
    rcases h_surj w₂ with ⟨v₂, rfl⟩
    rw [Subsingleton.elim v₁ v₂]
  have h_not_inj : ¬ Function.Injective T.dualMap := by
    intro h_inj
    exact h_not_surj ((surjective_iff_dualMap_injective T).mpr h_inj)
  exact ⟨h_not_surj, h_not_inj⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy using `V = ℝ³` (`Fin 3 → ℝ`), `W = ℝ²` (`Fin 2 → ℝ`),
and the coordinate projection `T(x₀, x₁, x₂) = (x₀, x₁)`, which is surjective and whose dual map
is injective.
-/
lemma surjective_iff_dualMap_injective_witness :
    let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => ![x 0, x 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun c x => by ext i; fin_cases i <;> simp }
    Function.Surjective T ∧ Function.Injective T.dualMap := by
  dsimp only
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have h_surj : Function.Surjective T := by
    intro y
    refine ⟨![y 0, y 1, 0], ?_⟩
    ext i
    fin_cases i <;> simp [T]
  exact ⟨h_surj, (surjective_iff_dualMap_injective T).mp h_surj⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.surjective_iff_dualMap_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_iff_dualMap_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.surjective_and_dualMap_injective_of_finrank_codomain_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_and_dualMap_injective_of_finrank_codomain_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.not_surjective_and_not_dualMap_injective_of_finrank_domain_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_surjective_and_not_dualMap_injective_of_finrank_domain_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.surjective_iff_dualMap_injective_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_iff_dualMap_injective_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
