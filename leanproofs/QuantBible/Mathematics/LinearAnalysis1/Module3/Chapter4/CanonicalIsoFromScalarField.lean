-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4
# Target: Canonical Isomorphism between a Vector Space and Linear Maps from the Scalar Field
# Markdown Proof:
  [[Proof of Canonical Isomorphism between a Vector Space and Linear Maps from the Scalar Field]]
# Primary Source:
  Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3D (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: The Markdown proof states the result for a scalar field `𝔽 ∈ {ℝ, ℂ}`
  and an arbitrary (not necessarily finite-dimensional) vector space `V` over `𝔽`.
  The Lean formalization generalizes `𝔽` to an arbitrary `[Field F]` and `V` to an arbitrary
  `[AddCommGroup V] [Module F V]`.
  Additional Lean-only technical typeclasses: None beyond `[Field F]`, `[AddCommGroup V]`, and
  `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

section CanonicalIso

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Constructs the linear map `a ↦ a • v` from the scalar field `F` into `V` for a fixed vector
`v ∈ V`, corresponding to steps (1) and (2) of the derivation.
-/
private def scalarActionMap (v : V) : F →ₗ[F] V where
  toFun a := a • v
  map_add' a b := add_smul a b v
  map_smul' lam a := by
    simp [mul_smul]

-- Zone 5: Primary Target Theorems
/--
Defines the canonical linear map `Ψ : V →ₗ[F] (F →ₗ[F] V)` given by `Ψ(v)(a) = a • v`,
verifying additivity and homogeneity as in steps (3) and (4) of the derivation.
-/
def canonicalPsi : V →ₗ[F] (F →ₗ[F] V) where
  toFun v := scalarActionMap v
  map_add' u v := by
    apply LinearMap.ext
    intro a
    calc
      (scalarActionMap (F := F) (u + v)) a = a • (u + v) := rfl
      _ = a • u + a • v := smul_add a u v
      _ = (scalarActionMap (F := F) u + scalarActionMap (F := F) v) a := rfl
  map_smul' lam v := by
    apply LinearMap.ext
    intro a
    calc
      (scalarActionMap (F := F) (lam • v)) a = a • (lam • v) := rfl
      _ = (a * lam) • v := (mul_smul a lam v).symm
      _ = (lam * a) • v := by rw [mul_comm]
      _ = lam • (a • v) := mul_smul lam a v
      _ = (lam • scalarActionMap (F := F) v) a := rfl

/--
Defines the canonical evaluation linear map `Φ : (F →ₗ[F] V) →ₗ[F] V` given by `Φ(T) = T(1)`,
verifying additivity and homogeneity as in steps (5) and (6) of the derivation.
-/
def canonicalPhi : (F →ₗ[F] V) →ₗ[F] V where
  toFun T := T 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/--
Verifies that `canonicalPhi ∘ canonicalPsi = id` on `V`, corresponding to step (7).
-/
theorem canonical_phi_comp_psi (v : V) :
    canonicalPhi (canonicalPsi (F := F) v) = v := by
  calc
    canonicalPhi (canonicalPsi (F := F) v) = (scalarActionMap (F := F) v) 1 := rfl
    _ = (1 : F) • v := rfl
    _ = v := one_smul F v

/--
Verifies that `canonicalPsi ∘ canonicalPhi = id` on `F →ₗ[F] V`, corresponding to step (8).
-/
theorem canonical_psi_comp_phi (T : F →ₗ[F] V) :
    canonicalPsi (canonicalPhi T) = T := by
  apply LinearMap.ext
  intro a
  calc
    (canonicalPsi (canonicalPhi T)) a = a • T 1 := rfl
    _ = T (a • (1 : F)) := (T.map_smul a 1).symm
    _ = T a := by rw [smul_eq_mul, mul_one]

/--
Establishes the canonical linear isomorphism `V ≃ₗ[F] (F →ₗ[F] V)` with forward map
`Ψ(v)(a) = a • v` and inverse map `Φ(T) = T(1)`.
-/
def canonical_iso_from_scalar_field : V ≃ₗ[F] (F →ₗ[F] V) where
  toLinearMap := canonicalPsi (F := F) (V := V)
  invFun := canonicalPhi (F := F) (V := V)
  left_inv := canonical_phi_comp_psi
  right_inv := canonical_psi_comp_phi

end CanonicalIso

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies the non-vacuity and non-degeneracy of the canonical isomorphism on `V = Fin 2 → ℝ`,
matching the coordinate-space witness in the Markdown proof.
-/
lemma canonical_iso_from_scalar_field_witness :
    let e := canonical_iso_from_scalar_field (F := ℝ) (V := Fin 2 → ℝ)
    let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2
    let y : Fin 2 → ℝ := fun i => if i = 0 then 3 else 4
    e x 5 0 = 5 ∧ e x 5 1 = 10 ∧ e.symm (e x) = x ∧ x ≠ y := by
  dsimp [canonical_iso_from_scalar_field, canonicalPsi, canonicalPhi, scalarActionMap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (5 : ℝ) * (if (0 : Fin 2) = 0 then 1 else 2) = 5
    norm_num
  · change (5 : ℝ) * (if (1 : Fin 2) = 0 then 1 else 2) = 10
    norm_num
  · funext i
    simp
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.canonical_phi_comp_psi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_phi_comp_psi

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.canonical_psi_comp_phi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_psi_comp_phi

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.canonical_iso_from_scalar_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_iso_from_scalar_field

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.canonical_iso_from_scalar_field_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_iso_from_scalar_field_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
