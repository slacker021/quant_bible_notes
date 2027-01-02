-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Target: Proposition: Operator Representation of Bilinear Forms on Real Inner Product Spaces
# Markdown Proof:
  [[Proof of Operator Representation of Bilinear Forms on Real Inner Product Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Chapter 10
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  `V` is a finite-dimensional nonzero real inner product space, represented by
  `[NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]`.
  The inner product axioms for `β` beyond first-slot linearity (which is built into
  `LinearMap.BilinForm ℝ V`) are stated explicitly as symmetry, nonnegativity, and
  definiteness.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; uses Mathlib's `LinearMap.BilinForm`, `LinearMap.IsSymmetric`,
--  and `InnerProductSpace.toDual` directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
For a real inner product space `V`, if `inner ℝ u w = 0` for all `u : V`, then `w = 0`.
-/
private lemma eq_zero_of_forall_inner_eq_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : V}
    (h : ∀ u : V, inner ℝ u w = 0) : w = 0 := by
  exact inner_self_eq_zero.mp (h w)

-- Zone 5: Primary Target Theorems
/--
Existence and uniqueness of the representing linear operator: on a finite-dimensional
real inner product space `V`, every bilinear form `β` admits a unique linear operator
`T : V →ₗ[ℝ] V` such that `β u v = ⟪u, T v⟫` for all `u, v : V`.
-/
theorem exists_unique_operator_representing_bilinForm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (β : LinearMap.BilinForm ℝ V) :
    ∃! T : V →ₗ[ℝ] V, ∀ u v : V, β u v = inner ℝ u (T v) := by
  -- Define T v using the Riesz Representation Theorem (`InnerProductSpace.toDual`)
  let Tfun : V → V := fun v =>
    (InnerProductSpace.toDual ℝ V).symm (β.flip v).toContinuousLinearMap
  have hrep : ∀ u v : V, β u v = inner ℝ u (Tfun v) := by
    intro u v
    have h1 : inner ℝ (Tfun v) u = ((β.flip v).toContinuousLinearMap) u :=
      InnerProductSpace.toDual_symm_apply
    rw [real_inner_comm]
    simpa [LinearMap.flip_apply] using h1.symm
  -- Verify linearity of Tfun
  let T : V →ₗ[ℝ] V :=
    { toFun := Tfun
      map_add' := fun v₁ v₂ => by
        apply sub_eq_zero.mp
        apply eq_zero_of_forall_inner_eq_zero
        intro u
        rw [inner_sub_right, inner_add_right, ← hrep u (v₁ + v₂), ← hrep u v₁, ← hrep u v₂,
          map_add, sub_self]
      map_smul' := fun c v => by
        apply sub_eq_zero.mp
        apply eq_zero_of_forall_inner_eq_zero
        intro u
        simp only [RingHom.id_apply]
        rw [inner_sub_right, inner_smul_right, ← hrep u (c • v), ← hrep u v,
          map_smul, smul_eq_mul, sub_self] }
  refine ⟨T, hrep, ?_⟩
  -- Uniqueness
  intro S hS
  ext v
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_inner_eq_zero
  intro u
  rw [inner_sub_right, ← hS u v, show T v = Tfun v from rfl, ← hrep u v, sub_self]

/--
Equivalence of inner product and invertible positive operator: for the unique linear
operator `T : V →ₗ[ℝ] V` representing a bilinear form `β` via `β u v = ⟪u, T v⟫`,
`β` satisfies the inner product axioms (symmetry, nonnegativity, definiteness) if and
only if `T` is self-adjoint, positive (`∀ v, 0 ≤ ⟪T v, v⟫`), and invertible (bijective).
-/
theorem bilinForm_is_inner_product_iff_pos_invertible_operator
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (β : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V)
    (hT : ∀ u v : V, β u v = inner ℝ u (T v)) :
    ((∀ u v : V, β u v = β v u) ∧ (∀ v : V, 0 ≤ β v v) ∧ (∀ v : V, β v v = 0 → v = 0)) ↔
      (T.IsSymmetric ∧ (∀ v : V, 0 ≤ inner ℝ (T v) v) ∧ Function.Bijective T) := by
  constructor
  · -- (⇒) Inner product implies self-adjoint, positive, and invertible
    rintro ⟨hsym, hnonneg, hdef⟩
    have hTsym : T.IsSymmetric := by
      intro u v
      calc
        inner ℝ (T u) v = inner ℝ v (T u) := real_inner_comm v (T u)
        _ = β v u := (hT v u).symm
        _ = β u v := hsym v u
        _ = inner ℝ u (T v) := hT u v
    have hTpos : ∀ v : V, 0 ≤ inner ℝ (T v) v := by
      intro v
      rw [real_inner_comm, ← hT v v]
      exact hnonneg v
    have hTinj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      apply hdef v
      rw [hT v v, hv, inner_zero_right]
    have hTbij : Function.Bijective T :=
      ⟨hTinj, LinearMap.injective_iff_surjective.mp hTinj⟩
    exact ⟨hTsym, hTpos, hTbij⟩
  · -- (⇐) Self-adjoint, positive, and invertible implies inner product
    rintro ⟨hTsym, hTpos, hTbij⟩
    have hsym : ∀ u v : V, β u v = β v u := by
      intro u v
      calc
        β u v = inner ℝ u (T v) := hT u v
        _ = inner ℝ (T u) v := (hTsym u v).symm
        _ = inner ℝ v (T u) := (real_inner_comm (T u) v).symm
        _ = β v u := (hT v u).symm
    have hnonneg : ∀ v : V, 0 ≤ β v v := by
      intro v
      rw [hT v v, real_inner_comm]
      exact hTpos v
    have hdef : ∀ v : V, β v v = 0 → v = 0 := by
      intro v hv
      -- Show β v u = 0 for all u via the nonnegativity of β (v + t • u) (v + t • u)
      have hvanish : ∀ u : V, β v u = 0 := by
        intro u
        by_contra hne
        let t : ℝ := -β v u / (β u u + 1)
        have hpos_denom : 0 < β u u + 1 := by linarith [hnonneg u]
        have hquad : 0 ≤ β (v + t • u) (v + t • u) := hnonneg (v + t • u)
        have hexp :
            β (v + t • u) (v + t • u) = β v v + 2 * t * β v u + t ^ 2 * β u u := by
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [hsym u v]
          ring
        rw [hexp, hv] at hquad
        have hneg : 2 * t * β v u + t ^ 2 * β u u < 0 := by
          have hsq : 0 < (β v u) ^ 2 := sq_pos_of_ne_zero hne
          have hmul : (β u u + 1) ^ 2 * (2 * t * β v u + t ^ 2 * β u u) =
              -(β v u) ^ 2 * (β u u + 2) := by
            dsimp [t]
            field_simp [ne_of_gt hpos_denom]
            ring
          have hrhs : -(β v u) ^ 2 * (β u u + 2) < 0 := by
            nlinarith [hnonneg u, hsq]
          have hsqd : 0 < (β u u + 1) ^ 2 := sq_pos_of_pos hpos_denom
          nlinarith
        linarith
      have hTv : T v = 0 := by
        apply eq_zero_of_forall_inner_eq_zero
        intro u
        rw [← hT u v, hsym u v]
        exact hvanish u
      exact hTbij.1 (by rw [hTv, map_zero])
    exact ⟨hsym, hnonneg, hdef⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises and conclusion are jointly satisfiable on `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`) with `β(x, y) = x₀ y₀ + 2 x₁ y₁` and representing
operator `T(y₀, y₁) = (y₀, 2 y₁)`.
-/
lemma operator_representation_of_bilinForm_witness :
    ∃ (β : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ u v, β u v = inner ℝ u (T v)) ∧
      (T.IsSymmetric ∧ (∀ v, 0 ≤ inner ℝ (T v) v) ∧ Function.Bijective T) ∧
      ((∀ u v, β u v = β v u) ∧ (∀ v, 0 ≤ β v v) ∧ (∀ v, β v v = 0 → v = 0)) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![y 0, 2 * y 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c y => by
        ext i
        fin_cases i <;> simp <;> ring }
  let β : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.mk₂ ℝ (fun x y => inner ℝ x (T y))
      (fun x₁ x₂ y => inner_add_left x₁ x₂ (T y))
      (fun c x y => by simp [inner_smul_left])
      (fun x y₁ y₂ => by rw [map_add, inner_add_right])
      (fun c x y => by simp [map_smul, inner_smul_right])
  have hrep : ∀ u v, β u v = inner ℝ u (T v) := fun _ _ => rfl
  have hTsym : T.IsSymmetric := by
    intro u v
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hTpos : ∀ v, 0 ≤ inner ℝ (T v) v := by
    intro v
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext i
    have h0 := congr_fun (congr_arg (fun x => x.ofLp) hv) 0
    have h1 := congr_fun (congr_arg (fun x => x.ofLp) hv) 1
    fin_cases i
    · simpa [T] using h0
    · simpa [T] using h1
  have hTbij : Function.Bijective T :=
    ⟨hTinj, LinearMap.injective_iff_surjective.mp hTinj⟩
  have hprop : T.IsSymmetric ∧ (∀ v, 0 ≤ inner ℝ (T v) v) ∧ Function.Bijective T :=
    ⟨hTsym, hTpos, hTbij⟩
  exact ⟨β, T, hrep, hprop,
    (bilinForm_is_inner_product_iff_pos_invertible_operator β T hrep).mpr hprop⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.exists_unique_operator_representing_bilinForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_operator_representing_bilinForm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.bilinForm_is_inner_product_iff_pos_invertible_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bilinForm_is_inner_product_iff_pos_invertible_operator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.operator_representation_of_bilinForm_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_representation_of_bilinForm_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
