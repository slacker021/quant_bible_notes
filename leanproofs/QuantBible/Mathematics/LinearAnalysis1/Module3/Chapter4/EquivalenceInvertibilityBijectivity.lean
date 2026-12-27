-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4 - Invertibility and Isomorphisms
# Target: Theorem: Equivalence of Invertibility and Bijectivity for Linear Maps
# Markdown Proof: [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.69
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to an arbitrary `Field F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[AddCommGroup W]`, `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 5: Primary Target Theorem
/--
Establishes that a linear map `T : V →ₗ[F] W` between arbitrary vector spaces over a field `F`
admits a two-sided linear inverse if and only if `T` is both injective and surjective.
-/
theorem equivalence_invertibility_bijectivity
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) :
    (∃ S : W →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ↔
      Function.Injective T ∧ Function.Surjective T := by
  constructor
  · -- Forward direction: invertibility implies injectivity and surjectivity.
    rintro ⟨S, h_st, h_ts⟩
    constructor
    · -- Step 1: Injectivity via left inverse S.
      intro u v h_eq
      calc
        u = (LinearMap.id : V →ₗ[F] V) u := rfl
        _ = (S.comp T) u := by rw [← h_st]
        _ = S (T u) := rfl
        _ = S (T v) := by rw [h_eq]
        _ = (S.comp T) v := rfl
        _ = (LinearMap.id : V →ₗ[F] V) v := by rw [h_st]
        _ = v := rfl
    · -- Step 2: Surjectivity via right inverse S.
      intro w
      refine ⟨S w, ?_⟩
      calc
        T (S w) = (T.comp S) w := rfl
        _ = (LinearMap.id : W →ₗ[F] W) w := by rw [h_ts]
        _ = w := rfl
  · -- Converse direction: injectivity and surjectivity imply invertibility.
    rintro ⟨h_inj, h_surj⟩
    let e : V ≃ W := Equiv.ofBijective T ⟨h_inj, h_surj⟩
    let s : W → V := e.symm
    -- Step 3: Right-inverse identity T (s w) = w.
    have h_ts_apply : ∀ w : W, T (s w) = w := e.apply_symm_apply
    -- Step 4: Left-inverse identity s (T v) = v.
    have h_st_apply : ∀ v : V, s (T v) = v := e.symm_apply_apply
    -- Step 5: Additivity of s via additivity of T and injectivity of T.
    have h_map_add : ∀ w₁ w₂ : W, s (w₁ + w₂) = s w₁ + s w₂ := by
      intro w₁ w₂
      apply h_inj
      calc
        T (s (w₁ + w₂)) = w₁ + w₂ := h_ts_apply (w₁ + w₂)
        _ = T (s w₁) + T (s w₂) := by rw [h_ts_apply w₁, h_ts_apply w₂]
        _ = T (s w₁ + s w₂) := (T.map_add (s w₁) (s w₂)).symm
    -- Step 6: Homogeneity of s via homogeneity of T and injectivity of T.
    have h_map_smul : ∀ (c : F) (w : W), s (c • w) = c • s w := by
      intro c w
      apply h_inj
      calc
        T (s (c • w)) = c • w := h_ts_apply (c • w)
        _ = c • T (s w) := by rw [h_ts_apply w]
        _ = T (c • s w) := (T.map_smul c (s w)).symm
    let S : W →ₗ[F] V :=
      { toFun := s
        map_add' := h_map_add
        map_smul' := fun c w => by
          simpa using h_map_smul c w }
    refine ⟨S, ?_, ?_⟩
    · ext v
      exact h_st_apply v
    · ext w
      exact h_ts_apply w

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the shear operator `T(x₁, x₂) = (x₁ + x₂, x₂)` on `ℝ × ℝ` provides an explicit
non-degenerate witness satisfying both invertibility and bijectivity simultaneously.
-/
lemma equivalence_invertibility_bijectivity_witness :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      (∃ S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ∧
      Function.Injective T ∧
      Function.Surjective T ∧
      T (1, 0) ≠ T (0, 0) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 - p.2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  have h_inv : S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id := by
    constructor <;> ext p <;> dsimp [T, S] <;> ring
  have h_bij : Function.Injective T ∧ Function.Surjective T :=
    (equivalence_invertibility_bijectivity T).mp ⟨S, h_inv⟩
  have h_nondeg : T (1, 0) ≠ T (0, 0) := by
    intro h
    have h_fst : (1 : ℝ) + 0 = 0 + 0 := congr_arg Prod.fst h
    norm_num at h_fst
  exact ⟨T, ⟨S, h_inv⟩, h_bij.1, h_bij.2, h_nondeg⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_invertibility_bijectivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_invertibility_bijectivity

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_invertibility_bijectivity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_invertibility_bijectivity_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
