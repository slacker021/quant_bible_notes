-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 5 - Products and Quotients of Vector Spaces
# Target: Propositions 1–3: Universal-Property Isomorphisms for Products of Vector Spaces
# Markdown Proof: [[Proof of Universal-Property Isomorphisms for Products of Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3D / Section 3E, Exercises on Universal Properties of Products
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Generalizes the scalar field `F` from `ℝ` or `ℂ` to an arbitrary
  `[Field F]` and omits the positivity assumption `m ≥ 1` (the proofs hold uniformly for all
  `m : ℕ`, including `m = 0`). Each finite product `V₁ × ⋯ × Vₘ` is modeled as the dependent
  function space `∀ k : Fin m, V k` with its canonical componentwise `Module F` structure.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- None; canonical Mathlib types `LinearMap`, `LinearEquiv`, `LinearMap.single`,
-- `LinearMap.proj`, and `Pi.single` are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
-- None needed; each proof follows the Markdown derivation directly via `calc` and `simp`.

-- Zone 5: Primary Target Theorems

section Proposition1

/--
Proposition 1: The canonical splitting map
`Φ(T) := fun k => T.comp (LinearMap.single F V k)` is a linear isomorphism
`((∀ k : Fin m, V k) →ₗ[F] W) ≃ₗ[F] (∀ k : Fin m, V k →ₗ[F] W)`.
-/
def universal_property_product_domain
    {F : Type*} [Field F]
    {m : ℕ}
    {V : Fin m → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)]
    {W : Type*} [AddCommGroup W] [Module F W] :
    ((∀ k : Fin m, V k) →ₗ[F] W) ≃ₗ[F] (∀ k : Fin m, V k →ₗ[F] W) where
  toFun T k := T.comp (LinearMap.single F V k)
  map_add' S T := by
    ext k v
    change (S + T) (Pi.single k v) = S (Pi.single k v) + T (Pi.single k v)
    rfl
  map_smul' c T := by
    ext k v
    change (c • T) (Pi.single k v) = c • T (Pi.single k v)
    rfl
  invFun f :=
    { toFun := fun v => ∑ k : Fin m, f k (v k)
      map_add' := fun u v => by
        simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp_rw [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  left_inv T := by
    apply LinearMap.ext
    intro v
    have h_decomp : v = ∑ k : Fin m, Pi.single k (v k) := by
      ext j
      simp [Finset.sum_apply]
    calc
      ∑ k : Fin m, T (Pi.single k (v k))
          = T (∑ k : Fin m, Pi.single k (v k)) := (map_sum T _ _).symm
      _ = T v := by rw [← h_decomp]
  right_inv f := by
    ext r w
    change ∑ k : Fin m, f k (Pi.single r w k) = f r w
    rw [Finset.sum_eq_single r]
    · simp [Pi.single_eq_same]
    · intro k _ hkr
      rw [Pi.single_eq_of_ne hkr, map_zero]
    · intro hr
      exact absurd (Finset.mem_univ r) hr

/--
Verifies the explicit evaluation formula for `universal_property_product_domain`.
-/
lemma universal_property_product_domain_apply
    {F : Type*} [Field F]
    {m : ℕ}
    {V : Fin m → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : (∀ k : Fin m, V k) →ₗ[F] W)
    (k : Fin m) :
    universal_property_product_domain T k = T.comp (LinearMap.single F V k) :=
  rfl

end Proposition1

section Proposition2

/--
Proposition 2: The canonical projection map
`Ψ(T) := fun k => (LinearMap.proj k).comp T` is a linear isomorphism
`(V →ₗ[F] (∀ k : Fin m, W k)) ≃ₗ[F] (∀ k : Fin m, V →ₗ[F] W k)`.
-/
def universal_property_product_codomain
    {F : Type*} [Field F]
    {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Fin m → Type*} [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)] :
    (V →ₗ[F] (∀ k : Fin m, W k)) ≃ₗ[F] (∀ k : Fin m, V →ₗ[F] W k) where
  toFun T k := (LinearMap.proj k).comp T
  map_add' S T := by
    ext k v
    rfl
  map_smul' c T := by
    ext k v
    rfl
  invFun f :=
    { toFun := fun v k => f k v
      map_add' := fun u v => by
        ext k
        exact map_add (f k) u v
      map_smul' := fun c v => by
        ext k
        exact map_smul (f k) c v }
  left_inv T := by
    ext v k
    rfl
  right_inv f := by
    ext k v
    rfl

/--
Verifies the explicit evaluation formula for `universal_property_product_codomain`.
-/
lemma universal_property_product_codomain_apply
    {F : Type*} [Field F]
    {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Fin m → Type*} [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)]
    (T : V →ₗ[F] (∀ k : Fin m, W k))
    (k : Fin m) :
    universal_property_product_codomain T k = (LinearMap.proj k).comp T :=
  rfl

end Proposition2

section Proposition3

/--
Proposition 3: The canonical evaluation map at the standard basis vectors `e_k = Pi.single k 1`,
`Θ(T) := fun k => T (Pi.single k 1)`, is a linear isomorphism
`((Fin m → F) →ₗ[F] V) ≃ₗ[F] (Fin m → V)`.
-/
def universal_property_product_eval
    {F : Type*} [Field F]
    {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module F V] :
    ((Fin m → F) →ₗ[F] V) ≃ₗ[F] (Fin m → V) where
  toFun T k := T (Pi.single k (1 : F))
  map_add' S T := by
    ext k
    rfl
  map_smul' c T := by
    ext k
    rfl
  invFun v :=
    { toFun := fun x => ∑ k : Fin m, x k • v k
      map_add' := fun x y => by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  left_inv T := by
    apply LinearMap.ext
    intro x
    have h_decomp : x = ∑ k : Fin m, x k • Pi.single k (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      ∑ k : Fin m, x k • T (Pi.single k (1 : F))
          = ∑ k : Fin m, T (x k • Pi.single k (1 : F)) := by
            simp_rw [map_smul]
      _ = T (∑ k : Fin m, x k • Pi.single k (1 : F)) := (map_sum T _ _).symm
      _ = T x := by rw [← h_decomp]
  right_inv v := by
    ext r
    change ∑ k : Fin m, ((Pi.single r (1 : F) : Fin m → F) k) • v k = v r
    rw [Finset.sum_eq_single r]
    · simp [Pi.single_eq_same]
    · intro k _ hkr
      rw [Pi.single_eq_of_ne hkr, zero_smul]
    · intro hr
      exact absurd (Finset.mem_univ r) hr

/--
Verifies the explicit evaluation formula for `universal_property_product_eval`.
-/
lemma universal_property_product_eval_apply
    {F : Type*} [Field F]
    {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : (Fin m → F) →ₗ[F] V)
    (k : Fin m) :
    universal_property_product_eval T k = T (Pi.single k (1 : F)) :=
  rfl

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies the explicit non-degenerate witness `m = 2`, `F = ℝ`, and `V = W = V₁ = V₂ = W₁ = W₂ = ℝ`
satisfying all three universal-property isomorphisms simultaneously, with non-zero image values.
-/
lemma universal_property_product_witness :
    let Φ := @universal_property_product_domain ℝ _ 2 (fun _ => ℝ) _ _ ℝ _ _
    let Ψ := @universal_property_product_codomain ℝ _ 2 ℝ _ _ (fun _ => ℝ) _ _
    let Θ := @universal_property_product_eval ℝ _ 2 ℝ _ _
    (∃ T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, Φ T ≠ 0) ∧
    (∃ T : ℝ →ₗ[ℝ] (Fin 2 → ℝ), Ψ T ≠ 0) ∧
    (∃ T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, Θ T ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨LinearMap.proj (0 : Fin 2), ?_⟩
    intro h_zero
    have h_val : universal_property_product_domain
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) 0 1 = 0 := by
      rw [h_zero]
      rfl
    simp [universal_property_product_domain_apply, Pi.single_eq_same] at h_val
  · refine ⟨LinearMap.single ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2), ?_⟩
    intro h_zero
    have h_val : universal_property_product_codomain
        (LinearMap.single ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)) 0 1 = 0 := by
      rw [h_zero]
      rfl
    simp [universal_property_product_codomain_apply, Pi.single_eq_same] at h_val
  · refine ⟨LinearMap.proj (0 : Fin 2), ?_⟩
    intro h_zero
    have h_val : universal_property_product_eval
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) 0 = 0 := by
      rw [h_zero]
      rfl
    simp [universal_property_product_eval_apply, Pi.single_eq_same] at h_val

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_product_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_product_domain

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_product_domain_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_product_domain_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_product_codomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_product_codomain

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_product_codomain_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_product_codomain_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_product_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_product_eval

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_product_eval_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_product_eval_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_product_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5
