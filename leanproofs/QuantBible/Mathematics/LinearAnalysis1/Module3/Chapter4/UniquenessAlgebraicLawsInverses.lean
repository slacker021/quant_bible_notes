-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4 - Invertibility and Isomorphisms
# Target: Propositions 1, 2 & 3: Uniqueness and Algebraic Laws of Operator Inverses
# Markdown Proof: [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3D
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to an arbitrary `Field F`.
  No finite-dimensionality hypothesis is required for any of the three propositions.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup U/V/W]`,
  `[Module F U/V/W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

section Proposition1

-- Zone 5: Proposition 1
/--
Uniqueness of the inverse of a linear map: if `S₁` is a left inverse of `T` (`S₁.comp T = id`)
and `S₂` is a right inverse of `T` (`T.comp S₂ = id`), then `S₁ = S₂`.
-/
theorem unique_operator_inverse
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) (S₁ S₂ : W →ₗ[F] V)
    (h_left : S₁.comp T = LinearMap.id)
    (h_right : T.comp S₂ = LinearMap.id) :
    S₁ = S₂ := by
  ext w
  calc
    S₁ w = S₁ ((LinearMap.id : W →ₗ[F] W) w) := rfl
    _ = S₁ ((T.comp S₂) w) := by rw [h_right]
    _ = (S₁.comp T) (S₂ w) := rfl
    _ = (LinearMap.id : V →ₗ[F] V) (S₂ w) := by rw [h_left]
    _ = S₂ w := rfl

end Proposition1

section Proposition2

-- Zone 5: Proposition 2
/--
Inverse of the inverse: if `T_inv` is a two-sided inverse of `T`, then `T_inv` is invertible
with two-sided inverse `T`, and any two-sided inverse `R` of `T_inv` equals `T`.
-/
theorem inverse_of_inverse
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) (T_inv : W →ₗ[F] V)
    (h_left : T_inv.comp T = LinearMap.id)
    (h_right : T.comp T_inv = LinearMap.id) :
    T.comp T_inv = LinearMap.id ∧
      T_inv.comp T = LinearMap.id ∧
      ∀ R : V →ₗ[F] W, R.comp T_inv = LinearMap.id → T_inv.comp R = LinearMap.id → R = T := by
  refine ⟨h_right, h_left, ?_⟩
  intro R h_r_left _h_r_right
  exact unique_operator_inverse T_inv R T h_r_left h_left

end Proposition2

section Proposition3

-- Zone 5: Proposition 3
/--
Inverse of a composition: if `T : U →ₗ[F] V` and `S : V →ₗ[F] W` have two-sided inverses
`T_inv` and `S_inv`, then `S.comp T` is invertible with two-sided inverse `T_inv.comp S_inv`,
and any two-sided inverse `R` of `S.comp T` equals `T_inv.comp S_inv`.
-/
theorem inverse_of_composition
    {F : Type*} [Field F]
    {U V W : Type*}
    [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    (T : U →ₗ[F] V) (S : V →ₗ[F] W)
    (T_inv : V →ₗ[F] U) (S_inv : W →ₗ[F] V)
    (h_t_left : T_inv.comp T = LinearMap.id)
    (h_t_right : T.comp T_inv = LinearMap.id)
    (h_s_left : S_inv.comp S = LinearMap.id)
    (h_s_right : S.comp S_inv = LinearMap.id) :
    (T_inv.comp S_inv).comp (S.comp T) = LinearMap.id ∧
      (S.comp T).comp (T_inv.comp S_inv) = LinearMap.id ∧
      ∀ R : W →ₗ[F] U,
        R.comp (S.comp T) = LinearMap.id →
        (S.comp T).comp R = LinearMap.id →
        R = T_inv.comp S_inv := by
  have h_comp_left : (T_inv.comp S_inv).comp (S.comp T) = LinearMap.id := by
    ext u
    calc
      ((T_inv.comp S_inv).comp (S.comp T)) u = T_inv ((S_inv.comp S) (T u)) := rfl
      _ = T_inv (T u) := by rw [h_s_left]; rfl
      _ = (T_inv.comp T) u := rfl
      _ = u := by rw [h_t_left]; rfl
  have h_comp_right : (S.comp T).comp (T_inv.comp S_inv) = LinearMap.id := by
    ext w
    calc
      ((S.comp T).comp (T_inv.comp S_inv)) w = S ((T.comp T_inv) (S_inv w)) := rfl
      _ = S (S_inv w) := by rw [h_t_right]; rfl
      _ = (S.comp S_inv) w := rfl
      _ = w := by rw [h_s_right]; rfl
  refine ⟨h_comp_left, h_comp_right, ?_⟩
  intro R h_r_left _h_r_right
  exact unique_operator_inverse (S.comp T) R (T_inv.comp S_inv) h_r_left h_comp_right

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of Propositions 1, 2, and 3 are jointly satisfied on `ℝ × ℝ` by the
explicit operators `T(x₁, x₂) = (x₁ + x₂, x₂)` and `S(x₁, x₂) = (2 x₁, x₂)` with inverses
`T⁻¹(x₁, x₂) = (x₁ - x₂, x₂)` and `S⁻¹(x₁, x₂) = (x₁ / 2, x₂)`.
-/
lemma uniqueness_algebraic_laws_inverses_witness :
    ∃ (T S T_inv S_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      T_inv.comp T = LinearMap.id ∧
      T.comp T_inv = LinearMap.id ∧
      S_inv.comp S = LinearMap.id ∧
      S.comp S_inv = LinearMap.id ∧
      (T_inv.comp S_inv).comp (S.comp T) = LinearMap.id ∧
      (S.comp T).comp (T_inv.comp S_inv) = LinearMap.id ∧
      T (1, 0) ≠ T (0, 0) ∧
      S (1, 0) ≠ S (0, 0) := by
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
  let T_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 - p.2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (2 * p.1, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  let S_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 / 2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  have h_t_left : T_inv.comp T = LinearMap.id := by
    ext p
    · dsimp [T, T_inv]; ring
    · rfl
  have h_t_right : T.comp T_inv = LinearMap.id := by
    ext p
    · dsimp [T, T_inv]; ring
    · rfl
  have h_s_left : S_inv.comp S = LinearMap.id := by
    ext p
    · dsimp [S, S_inv]; ring
    · rfl
  have h_s_right : S.comp S_inv = LinearMap.id := by
    ext p
    · dsimp [S, S_inv]; ring
    · rfl
  have h_prop3 := inverse_of_composition T S T_inv S_inv h_t_left h_t_right h_s_left h_s_right
  have h_t_nondeg : T (1, 0) ≠ T (0, 0) := by
    intro h
    have h_fst : (1 : ℝ) + 0 = 0 + 0 := congr_arg Prod.fst h
    norm_num at h_fst
  have h_s_nondeg : S (1, 0) ≠ S (0, 0) := by
    intro h
    have h_fst : (2 : ℝ) * 1 = 2 * 0 := congr_arg Prod.fst h
    norm_num at h_fst
  exact ⟨T, S, T_inv, S_inv, h_t_left, h_t_right, h_s_left, h_s_right,
    h_prop3.1, h_prop3.2.1, h_t_nondeg, h_s_nondeg⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.unique_operator_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_operator_inverse

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.inverse_of_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_of_inverse

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.inverse_of_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_of_composition

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.uniqueness_algebraic_laws_inverses_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_algebraic_laws_inverses_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
