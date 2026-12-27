import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 1
# Target: Theorem: Simplicity of the Operator Algebra
# Markdown Proof: [[Proof of Simplicity of the Operator Algebra]]
# Primary Source: Axler, S., *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to an arbitrary `[Field F]`.
  Additional Lean-only technical typeclasses:
  `[AddCommGroup V] [Module F V] [FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Produces a linear functional evaluating to `1` on a given nonzero vector.
-/
private lemma exists_functional_apply_eq_one
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    {u : V}
    (hu : u ≠ 0) :
    ∃ φ : V →ₗ[F] F, φ u = 1 := by
  have h_inj : Function.Injective (LinearMap.toSpanSingleton F V u) := by
    intro a b hab
    simp only [LinearMap.toSpanSingleton_apply] at hab
    have h_sub : (a - b) • u = 0 := by
      rw [sub_smul, hab, sub_self]
    have h_zero : a - b = 0 := (smul_eq_zero.mp h_sub).resolve_right hu
    exact sub_eq_zero.mp h_zero
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton F V u)
    (LinearMap.ker_eq_bot.mpr h_inj)
  refine ⟨φ, ?_⟩
  have h_eval := LinearMap.congr_fun hφ (1 : F)
  simpa [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul] using h_eval

-- Zone 5: Primary Target Theorem
/--
Verifies that the zero subspace `⊥` is a two-sided ideal of the operator algebra `V →ₗ[F] V`.
-/
theorem zero_ideal_is_two_sided
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V] :
    (∀ T : V →ₗ[F] V, ∀ e ∈ (⊥ : Submodule F (V →ₗ[F] V)),
      T.comp e ∈ (⊥ : Submodule F (V →ₗ[F] V))) ∧
    (∀ e ∈ (⊥ : Submodule F (V →ₗ[F] V)), ∀ T : V →ₗ[F] V,
      e.comp T ∈ (⊥ : Submodule F (V →ₗ[F] V))) := by
  constructor
  · intro T e he
    rw [Submodule.mem_bot] at he ⊢
    rw [he, LinearMap.comp_zero]
  · intro e he T
    rw [Submodule.mem_bot] at he ⊢
    rw [he, LinearMap.zero_comp]

/--
Verifies that the full operator algebra `⊤` is a two-sided ideal of `V →ₗ[F] V`.
-/
theorem top_ideal_is_two_sided
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V] :
    (∀ T : V →ₗ[F] V, ∀ e ∈ (⊤ : Submodule F (V →ₗ[F] V)),
      T.comp e ∈ (⊤ : Submodule F (V →ₗ[F] V))) ∧
    (∀ e ∈ (⊤ : Submodule F (V →ₗ[F] V)), ∀ T : V →ₗ[F] V,
      e.comp T ∈ (⊤ : Submodule F (V →ₗ[F] V))) := by
  exact ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩

/--
Establishes that the only two-sided ideals of the endomorphism algebra `V →ₗ[F] V` of a
finite-dimensional vector space `V` over a field `F` are `⊥` and `⊤`.
-/
theorem simplicity_of_operator_algebra
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (E : Submodule F (V →ₗ[F] V))
    (h_left : ∀ T : V →ₗ[F] V, ∀ e ∈ E, T.comp e ∈ E)
    (h_right : ∀ e ∈ E, ∀ T : V →ₗ[F] V, e.comp T ∈ E) :
    E = ⊥ ∨ E = ⊤ := by
  by_cases h_bot : E = ⊥
  · exact Or.inl h_bot
  · right
    -- Milestone 1: Extract a nonzero operator `e ∈ E` and a vector `u₀` with `e u₀ ≠ 0`.
    have h_exists_ne : ∃ e ∈ E, e ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply h_bot
      ext e
      simp only [Submodule.mem_bot]
      exact ⟨fun he => h_all e he, fun he => he ▸ E.zero_mem⟩
    obtain ⟨e, he_mem, he_ne⟩ := h_exists_ne
    have h_exists_u : ∃ u : V, e u ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply he_ne
      ext v
      exact h_all v
    obtain ⟨u₀, hu₀⟩ := h_exists_u
    -- Milestone 2: Fix a finite basis of `V` and a functional `φ` with `φ (e u₀) = 1`.
    let b := Module.finBasis F V
    obtain ⟨φ, hφ⟩ := exists_functional_apply_eq_one (F := F) hu₀
    -- Milestone 3: Construct diagonal elementary operators `E_ii ∈ E` for each basis index `i`.
    have h_diag_mem : ∀ i : Fin (Module.finrank F V),
        b.constr F (fun k => if k = i then b i else 0) ∈ E := by
      intro i
      let T₁ : V →ₗ[F] V := b.constr F (fun k => if k = i then u₀ else 0)
      let T₂ : V →ₗ[F] V := φ.smulRight (b i)
      have h_comp_mem : T₂.comp (e.comp T₁) ∈ E := h_left T₂ _ (h_right e he_mem T₁)
      have h_eq : T₂.comp (e.comp T₁) = b.constr F (fun k => if k = i then b i else 0) := by
        apply b.ext
        intro k
        simp only [LinearMap.comp_apply, Module.Basis.constr_basis]
        by_cases hk : k = i
        · subst hk
          simp only [↓reduceIte, T₁, T₂, Module.Basis.constr_basis, LinearMap.smulRight_apply, hφ,
            one_smul]
        · simp only [hk, ↓reduceIte, T₁, T₂, Module.Basis.constr_basis, map_zero]
      rwa [h_eq] at h_comp_mem
    -- Milestone 4: Sum the diagonal operators to recover the identity operator in `E`.
    have h_sum_mem : (∑ i : Fin (Module.finrank F V),
        b.constr F (fun k => if k = i then b i else 0)) ∈ E :=
      E.sum_mem (fun i _ => h_diag_mem i)
    have h_id_eq : (∑ i : Fin (Module.finrank F V),
        b.constr F (fun k => if k = i then b i else 0)) = LinearMap.id := by
      apply b.ext
      intro k
      simp only [LinearMap.sum_apply, Module.Basis.constr_basis, LinearMap.id_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    have h_id_mem : (LinearMap.id : V →ₗ[F] V) ∈ E := by
      rwa [h_id_eq] at h_sum_mem
    -- Milestone 5: Every operator `T` satisfies `T = T.comp id ∈ E`, so `E = ⊤`.
    ext T
    simp only [Submodule.mem_top, iff_true]
    have h_T_mem : T.comp LinearMap.id ∈ E := h_left T LinearMap.id h_id_mem
    simpa [LinearMap.comp_id] using h_T_mem

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `simplicity_of_operator_algebra` are jointly satisfiable on the
non-trivial finite-dimensional vector space `Fin 2 → ℝ` with the full ideal `⊤`, where
`LinearMap.id ≠ 0`.
-/
lemma simplicity_of_operator_algebra_witness :
    ∃ (E : Submodule ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))),
      (∀ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ e ∈ E, T.comp e ∈ E) ∧
      (∀ e ∈ E, ∀ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), e.comp T ∈ E) ∧
      Nontrivial (Fin 2 → ℝ) ∧
      (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ≠ 0 := by
  refine ⟨⊤, fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top, inferInstance, ?_⟩
  intro h
  have h_eval := LinearMap.congr_fun h (fun _ : Fin 2 => (1 : ℝ))
  simp only [LinearMap.id_apply, LinearMap.zero_apply] at h_eval
  have h_coord := congr_fun h_eval 0
  norm_num at h_coord

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.zero_ideal_is_two_sided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_ideal_is_two_sided

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.top_ideal_is_two_sided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms top_ideal_is_two_sided

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.simplicity_of_operator_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simplicity_of_operator_algebra

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.simplicity_of_operator_algebra_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simplicity_of_operator_algebra_witness

end QuantBible.LinearAnalysis1.Module3.Chapter1
