-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.EquivalentConditionsForEigenvalues

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 1 — Invariant Subspaces
# Target: Theorem: Spectral Invariance of Operator Products and Dual Operators
# Markdown Proof: [[Proof of Spectral Invariance of Operator Products and Dual Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 5
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to an arbitrary `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that on a finite-dimensional vector space `V`, every eigenvalue of `S ∘ T` is also
an eigenvalue of `T ∘ S`.
-/
private lemma eigenvalue_comp_imp
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (S T : V →ₗ[𝔽] V)
    (lam : 𝔽)
    (h : ∃ v : V, v ≠ 0 ∧ (S.comp T) v = lam • v) :
    ∃ w : V, w ≠ 0 ∧ (T.comp S) w = lam • w := by
  by_cases hlam : lam = 0
  · subst hlam
    -- Case lam = 0: ST is not bijective; assume for contradiction that TS is bijective.
    have hST_equiv := equivalent_conditions_for_eigenvalues (S.comp T) 0
    have hST_not_bij :
        ¬ Function.Bijective ((S.comp T) - (0 : 𝔽) • (LinearMap.id : V →ₗ[𝔽] V)) :=
      hST_equiv.2.2.mp (hST_equiv.2.1.mp (hST_equiv.1.mp h))
    simp only [zero_smul, sub_zero] at hST_not_bij
    by_contra h_not_eig
    have hTS_equiv := equivalent_conditions_for_eigenvalues (T.comp S) 0
    have hTS_bij :
        Function.Bijective ((T.comp S) - (0 : 𝔽) • (LinearMap.id : V →ₗ[𝔽] V)) := by
      by_contra hTS_not_bij
      exact h_not_eig (hTS_equiv.1.mpr (hTS_equiv.2.1.mpr (hTS_equiv.2.2.mpr hTS_not_bij)))
    simp only [zero_smul, sub_zero] at hTS_bij
    have hS_inj : Function.Injective S := by
      intro u₁ u₂ hu
      apply hTS_bij.1
      change T (S u₁) = T (S u₂)
      exact congrArg T hu
    have hT_surj : Function.Surjective T := by
      intro y
      rcases hTS_bij.2 y with ⟨u, hu⟩
      exact ⟨S u, hu⟩
    have hS_surj : Function.Surjective S := LinearMap.injective_iff_surjective.mp hS_inj
    have hT_inj : Function.Injective T := LinearMap.injective_iff_surjective.mpr hT_surj
    exact hST_not_bij ⟨hS_inj.comp hT_inj, hS_surj.comp hT_surj⟩
  · -- Case lam ≠ 0: w = T v is a nonzero eigenvector of TS for lam.
    rcases h with ⟨v, hv_ne, hv_eig⟩
    refine ⟨T v, ?_, ?_⟩
    · intro hTv_zero
      have hST_zero : (S.comp T) v = 0 := by
        change S (T v) = 0
        rw [hTv_zero, map_zero]
      have hsmul_ne : lam • v ≠ 0 := smul_ne_zero hlam hv_ne
      exact hsmul_ne (hv_eig.symm.trans hST_zero)
    · change T (S (T v)) = lam • T v
      change S (T v) = lam • v at hv_eig
      rw [hv_eig, map_smul]

/--
Dual linearity identity `(T - lam • I_V)' = T' - lam • I_{V'}`.
-/
private lemma dualMap_sub_smul_id
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam : 𝔽) :
    (T - lam • (LinearMap.id : V →ₗ[𝔽] V)).dualMap =
      T.dualMap - lam • (LinearMap.id : Module.Dual 𝔽 V →ₗ[𝔽] Module.Dual 𝔽 V) := by
  ext φ v
  simp [LinearMap.dualMap_apply, LinearMap.sub_apply, LinearMap.smul_apply]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for linear operators `S, T` on a finite-dimensional vector space `V`
over a field `𝔽`:
1. `S ∘ T` and `T ∘ S` have the exact same eigenvalues (`σ(ST) = σ(TS)`).
2. The dual operator `T'` and `T` have the exact same eigenvalues (`σ(T') = σ(T)`).
-/
theorem spectral_invariance_of_operator_products_and_dual_operators
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (S T : V →ₗ[𝔽] V) :
    (∀ lam : 𝔽,
      (∃ v : V, v ≠ 0 ∧ (S.comp T) v = lam • v) ↔
        (∃ w : V, w ≠ 0 ∧ (T.comp S) w = lam • w)) ∧
    (∀ lam : 𝔽,
      (∃ φ : Module.Dual 𝔽 V, φ ≠ 0 ∧ T.dualMap φ = lam • φ) ↔
        (∃ v : V, v ≠ 0 ∧ T v = lam • v)) := by
  constructor
  · -- Part 1: σ(ST) = σ(TS) by symmetry.
    intro lam
    exact ⟨eigenvalue_comp_imp S T lam, eigenvalue_comp_imp T S lam⟩
  · -- Part 2: σ(T') = σ(T) via eigenvalue-invertibility equivalence and dual-map duality.
    intro lam
    have hT := equivalent_conditions_for_eigenvalues T lam
    have hT' := equivalent_conditions_for_eigenvalues T.dualMap lam
    have hT_iff :
        (∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔
          ¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) :=
      hT.1.trans hT.2.1
    have hT'_iff :
        (∃ φ : Module.Dual 𝔽 V, φ ≠ 0 ∧ T.dualMap φ = lam • φ) ↔
          ¬ Function.Injective
            (T.dualMap - lam • (LinearMap.id : Module.Dual 𝔽 V →ₗ[𝔽] Module.Dual 𝔽 V)) :=
      hT'.1
    rw [hT'_iff, hT_iff, ← dualMap_sub_smul_id T lam]
    exact not_congr (LinearMap.dualMap_injective_iff)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `spectral_invariance_of_operator_products_and_dual_operators`
are realized on `ℝ × ℝ` with `S(x₁, x₂) = (x₁ + x₂, x₂)` and `T(x₁, x₂) = (x₁, 0)`,
where `1` is an eigenvalue of `S ∘ T`, `T ∘ S`, `T`, and `T'`.
-/
lemma spectral_invariance_of_operator_products_and_dual_operators_witness :
    ∃ (S T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      (∃ v : ℝ × ℝ, v ≠ 0 ∧ (S.comp T) v = (1 : ℝ) • v) ∧
      (∃ w : ℝ × ℝ, w ≠ 0 ∧ (T.comp S) w = (1 : ℝ) • w) ∧
      (∃ v : ℝ × ℝ, v ≠ 0 ∧ T v = (1 : ℝ) • v) ∧
      (∃ φ : Module.Dual ℝ (ℝ × ℝ), φ ≠ 0 ∧ T.dualMap φ = (1 : ℝ) • φ) := by
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      map_add' := fun p q => by ext <;> simp; ring
      map_smul' := fun c p => by ext <;> simp; ring }
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1, 0)
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  have hv_ne : ((1, 0) : ℝ × ℝ) ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
    norm_num at h1
  have hST_eig : ∃ v : ℝ × ℝ, v ≠ 0 ∧ (S.comp T) v = (1 : ℝ) • v := by
    refine ⟨(1, 0), hv_ne, ?_⟩
    ext <;> simp [S, T]
  have hT_eig : ∃ v : ℝ × ℝ, v ≠ 0 ∧ T v = (1 : ℝ) • v := by
    refine ⟨(1, 0), hv_ne, ?_⟩
    ext <;> simp [T]
  have h_spec := spectral_invariance_of_operator_products_and_dual_operators S T
  exact ⟨S, T, hST_eig, (h_spec.1 1).mp hST_eig, hT_eig, (h_spec.2 1).mpr hT_eig⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.spectral_invariance_of_operator_products_and_dual_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_invariance_of_operator_products_and_dual_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.spectral_invariance_of_operator_products_and_dual_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_invariance_of_operator_products_and_dual_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
