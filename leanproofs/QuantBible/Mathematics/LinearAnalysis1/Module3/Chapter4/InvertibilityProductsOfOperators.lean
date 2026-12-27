-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceInvertibilityBijectivity

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4 - Invertibility and Isomorphisms
# Target: Propositions 1 & 2: Invertibility of Products of Operators
# Markdown Proof: [[Proof of Invertibility of Products of Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3D
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to an arbitrary `Field F`.
  Invertibility of an operator `A : V →ₗ[F] V` is expressed directly as
  `∃ B : V →ₗ[F] V, B.comp A = LinearMap.id ∧ A.comp B = LinearMap.id`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas
/--
For a linear operator `A` on a finite-dimensional vector space `V`, injectivity and
surjectivity are equivalent, so either implies invertibility.
-/
private lemma finite_dim_invertible_of_injective
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A : V →ₗ[F] V)
    (h_inj : Function.Injective A) :
    ∃ B : V →ₗ[F] V, B.comp A = LinearMap.id ∧ A.comp B = LinearMap.id := by
  have h_surj : Function.Surjective A :=
    LinearMap.injective_iff_surjective.mp h_inj
  exact (equivalence_invertibility_bijectivity A).mpr ⟨h_inj, h_surj⟩

/--
For a linear operator `A` on a finite-dimensional vector space `V`, surjectivity implies
invertibility.
-/
private lemma finite_dim_invertible_of_surjective
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A : V →ₗ[F] V)
    (h_surj : Function.Surjective A) :
    ∃ B : V →ₗ[F] V, B.comp A = LinearMap.id ∧ A.comp B = LinearMap.id := by
  have h_inj : Function.Injective A :=
    LinearMap.injective_iff_surjective.mpr h_surj
  exact (equivalence_invertibility_bijectivity A).mpr ⟨h_inj, h_surj⟩

/--
Equivalence of left and right inverses for linear operators on a finite-dimensional vector space:
if `A.comp B = id`, then `B.comp A = id`.
-/
private lemma finite_dim_left_inv_of_right_inv
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A B : V →ₗ[F] V)
    (h_ab : A.comp B = LinearMap.id) :
    B.comp A = LinearMap.id := by
  have h_surj : Function.Surjective A := by
    intro v
    refine ⟨B v, ?_⟩
    calc
      A (B v) = (A.comp B) v := rfl
      _ = (LinearMap.id : V →ₗ[F] V) v := by rw [h_ab]
      _ = v := rfl
  have h_inj : Function.Injective A :=
    LinearMap.injective_iff_surjective.mpr h_surj
  ext v
  apply h_inj
  calc
    A ((B.comp A) v) = (A.comp B) (A v) := rfl
    _ = (LinearMap.id : V →ₗ[F] V) (A v) := by rw [h_ab]
    _ = A v := rfl

section Proposition1

-- Zone 5: Proposition 1
/--
For linear operators `S, T` on a finite-dimensional vector space `V`, the product `S.comp T` is
invertible if and only if both `S` and `T` are invertible.
-/
theorem invertibility_product_iff
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S T : V →ₗ[F] V) :
    (∃ R : V →ₗ[F] V, R.comp (S.comp T) = LinearMap.id ∧ (S.comp T).comp R = LinearMap.id) ↔
      (∃ S_inv : V →ₗ[F] V, S_inv.comp S = LinearMap.id ∧ S.comp S_inv = LinearMap.id) ∧
      (∃ T_inv : V →ₗ[F] V, T_inv.comp T = LinearMap.id ∧ T.comp T_inv = LinearMap.id) := by
  constructor
  · -- Forward direction: ST invertible implies S and T invertible.
    intro h_st_inv
    have h_st_bij : Function.Injective (S.comp T) ∧ Function.Surjective (S.comp T) :=
      (equivalence_invertibility_bijectivity (S.comp T)).mp h_st_inv
    -- Step 1: Injectivity and invertibility of T.
    have h_t_inj : Function.Injective T := by
      intro u v h_eq
      apply h_st_bij.1
      calc
        (S.comp T) u = S (T u) := rfl
        _ = S (T v) := by rw [h_eq]
        _ = (S.comp T) v := rfl
    have h_t_inv : ∃ T_inv : V →ₗ[F] V, T_inv.comp T = LinearMap.id ∧ T.comp T_inv = LinearMap.id :=
      finite_dim_invertible_of_injective T h_t_inj
    -- Step 2: Surjectivity and invertibility of S.
    have h_s_surj : Function.Surjective S := by
      intro w
      rcases h_st_bij.2 w with ⟨v, hv⟩
      exact ⟨T v, hv⟩
    have h_s_inv : ∃ S_inv : V →ₗ[F] V, S_inv.comp S = LinearMap.id ∧ S.comp S_inv = LinearMap.id :=
      finite_dim_invertible_of_surjective S h_s_surj
    exact ⟨h_s_inv, h_t_inv⟩
  · -- Converse direction: S and T invertible implies ST invertible with inverse T⁻¹ S⁻¹.
    rintro ⟨⟨S_inv, h_s_left, h_s_right⟩, ⟨T_inv, h_t_left, h_t_right⟩⟩
    refine ⟨T_inv.comp S_inv, ?_, ?_⟩
    · ext v
      calc
        ((T_inv.comp S_inv).comp (S.comp T)) v = T_inv ((S_inv.comp S) (T v)) := rfl
        _ = T_inv (T v) := by rw [h_s_left]; rfl
        _ = (T_inv.comp T) v := rfl
        _ = v := by rw [h_t_left]; rfl
    · ext v
      calc
        ((S.comp T).comp (T_inv.comp S_inv)) v = S ((T.comp T_inv) (S_inv v)) := rfl
        _ = S (S_inv v) := by rw [h_t_right]; rfl
        _ = (S.comp S_inv) v := rfl
        _ = v := by rw [h_s_right]; rfl

end Proposition1

section Proposition2

-- Zone 5: Proposition 2
/--
If `S, T, U` are linear operators on a finite-dimensional vector space `V` satisfying
`S.comp (T.comp U) = id`, then `T` is invertible with unique two-sided inverse `U.comp S`.
-/
theorem operator_inverse_of_triple_product
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S T U : V →ₗ[F] V)
    (h_stu : S.comp (T.comp U) = LinearMap.id) :
    (U.comp S).comp T = LinearMap.id ∧
      T.comp (U.comp S) = LinearMap.id ∧
      ∀ T_inv : V →ₗ[F] V,
        T_inv.comp T = LinearMap.id → T.comp T_inv = LinearMap.id → T_inv = U.comp S := by
  -- Step 1: Rewrite S(TU) = I as (ST)U = I and apply left/right inverse equivalence.
  have h_st_u : (S.comp T).comp U = LinearMap.id := by
    ext v
    exact congr_arg (fun f => f v) h_stu
  have h_u_st : U.comp (S.comp T) = LinearMap.id :=
    finite_dim_left_inv_of_right_inv (S.comp T) U h_st_u
  -- Step 2: Reassociate to obtain (US)T = I.
  have h_us_t : (U.comp S).comp T = LinearMap.id := by
    ext v
    exact congr_arg (fun f => f v) h_u_st
  -- Step 3: Apply left/right inverse equivalence once more to get T(US) = I.
  have h_t_us : T.comp (U.comp S) = LinearMap.id :=
    finite_dim_left_inv_of_right_inv (U.comp S) T h_us_t
  -- Step 4: Uniqueness of the two-sided inverse.
  refine ⟨h_us_t, h_t_us, ?_⟩
  intro T_inv h_left _h_right
  ext v
  calc
    T_inv v = T_inv ((T.comp (U.comp S)) v) := by rw [h_t_us]; rfl
    _ = (T_inv.comp T) ((U.comp S) v) := rfl
    _ = (U.comp S) v := by rw [h_left]; rfl

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of Propositions 1 and 2 are jointly satisfied on `ℝ × ℝ` by the
explicit operators `S(x₁, x₂) = (x₁ + x₂, x₂)`, `T(x₁, x₂) = (2 x₁, x₂)`, and `U = T⁻¹ S⁻¹`.
-/
lemma invertibility_products_of_operators_witness :
    ∃ (S T U : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      S.comp (T.comp U) = LinearMap.id ∧
      (U.comp S).comp T = LinearMap.id ∧
      T.comp (U.comp S) = LinearMap.id ∧
      (∃ R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ),
        R.comp (S.comp T) = LinearMap.id ∧ (S.comp T).comp R = LinearMap.id) ∧
      S (1, 0) ≠ S (0, 0) ∧
      T (1, 0) ≠ T (0, 0) := by
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (2 * p.1, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  let U : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => ((p.1 - p.2) / 2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  have h_stu : S.comp (T.comp U) = LinearMap.id := by
    ext p <;> dsimp [S, T, U] <;> ring
  have h_prop2 := operator_inverse_of_triple_product S T U h_stu
  have h_st_inv :
      ∃ R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ),
        R.comp (S.comp T) = LinearMap.id ∧ (S.comp T).comp R = LinearMap.id :=
    ⟨U, by ext p <;> dsimp [S, T, U] <;> ring, h_stu⟩
  have h_s_nondeg : S (1, 0) ≠ S (0, 0) := by
    intro h
    have h_fst : (1 : ℝ) + 0 = 0 + 0 := congr_arg Prod.fst h
    norm_num at h_fst
  have h_t_nondeg : T (1, 0) ≠ T (0, 0) := by
    intro h
    have h_fst : (2 : ℝ) * 1 = 2 * 0 := congr_arg Prod.fst h
    norm_num at h_fst
  exact ⟨S, T, U, h_stu, h_prop2.1, h_prop2.2.1, h_st_inv, h_s_nondeg, h_t_nondeg⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.invertibility_product_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertibility_product_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.operator_inverse_of_triple_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_inverse_of_triple_product

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.invertibility_products_of_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertibility_products_of_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
