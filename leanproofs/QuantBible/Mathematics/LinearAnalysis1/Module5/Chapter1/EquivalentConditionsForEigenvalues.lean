-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 1 — Invariant Subspaces
# Target: Theorem: Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces
# Markdown Proof: [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm. 5.7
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
Relates the eigenvalue equation `T v = lam • v` to membership in the kernel of
`T - lam • LinearMap.id`.
-/
private lemma sub_smul_id_eq_zero_iff
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam : 𝔽)
    (v : V) :
    T v = lam • v ↔ (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) v = 0 := by
  have h_apply : (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) v = T v - lam • v := by
    simp [LinearMap.sub_apply, LinearMap.smul_apply]
  rw [h_apply, sub_eq_zero]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for a linear operator `T` on a finite-dimensional vector space `V`
over a field `𝔽` and a scalar `lam : 𝔽`, the following four conditions are mutually equivalent:
(a) `lam` is an eigenvalue of `T` (there exists nonzero `v ∈ V` with `T v = lam • v`),
(b) `T - lam • I_V` is not injective,
(c) `T - lam • I_V` is not surjective, and
(d) `T - lam • I_V` is not invertible (not bijective).
-/
theorem equivalent_conditions_for_eigenvalues
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam : 𝔽) :
    ((∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔
      ¬ Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V))) ∧
    (¬ Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
      ¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V))) ∧
    (¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
      ¬ Function.Bijective (T - lam • (LinearMap.id : V →ₗ[𝔽] V))) := by
  -- Milestone 1: Establish equivalence of (a) and (b) via the null-space criterion for injectivity.
  have h_ab :
      (∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔
        ¬ Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) := by
    constructor
    · rintro ⟨v, hv_ne, hv_eig⟩ h_inj
      have h_ker : (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) v = 0 :=
        (sub_smul_id_eq_zero_iff T lam v).mp hv_eig
      have h_zero : (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) 0 = 0 :=
        map_zero (T - lam • (LinearMap.id : V →ₗ[𝔽] V))
      exact hv_ne (h_inj (h_ker.trans h_zero.symm))
    · intro h_not_inj
      rw [← LinearMap.ker_eq_bot] at h_not_inj
      have h_exists : ∃ v ∈ LinearMap.ker (T - lam • (LinearMap.id : V →ₗ[𝔽] V)), v ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply h_not_inj
        exact (Submodule.eq_bot_iff _).mpr h_all
      rcases h_exists with ⟨v, hv_ker, hv_ne⟩
      refine ⟨v, hv_ne, ?_⟩
      exact (sub_smul_id_eq_zero_iff T lam v).mpr (LinearMap.mem_ker.mp hv_ker)
  -- Milestone 2: On a finite-dimensional space, injectivity, surjectivity, and bijectivity agree.
  have h_inj_iff_surj :
      Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
        Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) :=
    LinearMap.injective_iff_surjective
  have h_bc :
      ¬ Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
        ¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) :=
    not_congr h_inj_iff_surj
  have h_surj_iff_bij :
      Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
        Function.Bijective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) := by
    constructor
    · intro h_surj
      exact ⟨h_inj_iff_surj.mpr h_surj, h_surj⟩
    · intro h_bij
      exact h_bij.2
  have h_cd :
      ¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
        ¬ Function.Bijective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) :=
    not_congr h_surj_iff_bij
  exact ⟨h_ab, h_bc, h_cd⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `equivalent_conditions_for_eigenvalues` are realized on `ℝ × ℝ`
with `T(x₁, x₂) = (2 x₁, 3 x₂)` and `lam = 2`, where all four equivalent conditions hold
simultaneously with an explicit nonzero eigenvector `(1, 0)`.
-/
lemma equivalent_conditions_for_eigenvalues_witness :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (lam : ℝ) (v : ℝ × ℝ),
      v ≠ 0 ∧
      T v = lam • v ∧
      ¬ Function.Injective (T - lam • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) ∧
      ¬ Function.Surjective (T - lam • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) ∧
      ¬ Function.Bijective (T - lam • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (2 * p.1, 3 * p.2)
      map_add' := fun p q => by
        ext <;> dsimp <;> ring
      map_smul' := fun c p => by
        ext <;> dsimp <;> ring }
  have hv_ne : ((1, 0) : ℝ × ℝ) ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
    norm_num at h1
  have hv_eig : T (1, 0) = (2 : ℝ) • (1, 0) := by
    ext
    · dsimp [T]
    · dsimp [T]; norm_num
  have h_equiv := equivalent_conditions_for_eigenvalues T 2
  have h_not_inj :
      ¬ Function.Injective (T - (2 : ℝ) • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) :=
    h_equiv.1.mp ⟨(1, 0), hv_ne, hv_eig⟩
  have h_not_surj :
      ¬ Function.Surjective (T - (2 : ℝ) • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) :=
    h_equiv.2.1.mp h_not_inj
  have h_not_bij :
      ¬ Function.Bijective (T - (2 : ℝ) • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) :=
    h_equiv.2.2.mp h_not_surj
  exact ⟨T, 2, (1, 0), hv_ne, hv_eig, h_not_inj, h_not_surj, h_not_bij⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.equivalent_conditions_for_eigenvalues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_conditions_for_eigenvalues

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.equivalent_conditions_for_eigenvalues_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_conditions_for_eigenvalues_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
