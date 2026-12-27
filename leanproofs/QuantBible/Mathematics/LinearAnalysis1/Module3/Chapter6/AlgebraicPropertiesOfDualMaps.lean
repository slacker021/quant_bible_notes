-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Proposition 1 & Proposition 2: Algebraic Properties of Dual Maps
# Markdown Proof: [[Proof of Algebraic Properties of Dual Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 3.116 & 3.118
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary field `F` (specializing cleanly to `ℝ` and `ℂ`) and arbitrary (not necessarily
  finite-dimensional) vector spaces `U`, `V`, `W` over `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup U]`, `[Module F U]`,
  `[AddCommGroup V]`, `[Module F V]`, `[AddCommGroup W]`, `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Shared ambient spaces and canonical typeclasses only (never bundle `Prop` premises here)
variable {F : Type*} [Field F]
variable {U : Type*} [AddCommGroup U] [Module F U]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

section Proposition1

/--
Establishes that when `T : V →ₗ[F] W` is the zero linear map, its dual map `T.dualMap`
is the zero linear map from `Module.Dual F W` to `Module.Dual F V`.
-/
theorem dual_map_zero_of_eq_zero
    (T : V →ₗ[F] W)
    (hT : T = 0) :
    T.dualMap = 0 := by
  ext φ v
  calc
    (T.dualMap φ) v = φ (T v) := rfl
    _ = φ ((0 : V →ₗ[F] W) v) := by rw [hT]
    _ = φ 0 := rfl
    _ = 0 := φ.map_zero

/--
Establishes that the dual map of any linear map `T : V →ₗ[F] W` is a well-defined
linear map `W' →ₗ[F] V'` satisfying `(T' (φ + ψ)) v = (T' φ + T' ψ) v` and
`(T' (a • φ)) v = (a • T' φ) v`.
-/
theorem dual_map_linear
    (T : V →ₗ[F] W) :
    (∀ (φ ψ : Module.Dual F W), T.dualMap (φ + ψ) = T.dualMap φ + T.dualMap ψ) ∧
    (∀ (a : F) (φ : Module.Dual F W), T.dualMap (a • φ) = a • T.dualMap φ) := by
  constructor
  · intro φ ψ
    ext v
    calc
      (T.dualMap (φ + ψ)) v = (φ + ψ) (T v) := rfl
      _ = φ (T v) + ψ (T v) := rfl
      _ = (T.dualMap φ) v + (T.dualMap ψ) v := rfl
      _ = (T.dualMap φ + T.dualMap ψ) v := rfl
  · intro a φ
    ext v
    calc
      (T.dualMap (a • φ)) v = (a • φ) (T v) := rfl
      _ = a • φ (T v) := rfl
      _ = a • (T.dualMap φ) v := rfl
      _ = (a • T.dualMap φ) v := rfl

end Proposition1

section Proposition2

/--
Establishes additivity of the dual map assignment: `(S + T)' = S' + T'`.
-/
theorem dual_map_add
    (S T : V →ₗ[F] W) :
    (S + T).dualMap = S.dualMap + T.dualMap := by
  ext φ v
  calc
    ((S + T).dualMap φ) v = φ ((S + T) v) := rfl
    _ = φ (S v + T v) := rfl
    _ = φ (S v) + φ (T v) := φ.map_add (S v) (T v)
    _ = (S.dualMap φ) v + (T.dualMap φ) v := rfl
    _ = (S.dualMap φ + T.dualMap φ) v := rfl
    _ = ((S.dualMap + T.dualMap) φ) v := rfl

/--
Establishes homogeneity of the dual map assignment: `(a • T)' = a • T'`.
-/
theorem dual_map_smul
    (a : F)
    (T : V →ₗ[F] W) :
    (a • T).dualMap = a • T.dualMap := by
  ext φ v
  calc
    ((a • T).dualMap φ) v = φ ((a • T) v) := rfl
    _ = φ (a • T v) := rfl
    _ = a • φ (T v) := φ.map_smul a (T v)
    _ = a • (T.dualMap φ) v := rfl
    _ = (a • T.dualMap φ) v := rfl
    _ = ((a • T.dualMap) φ) v := rfl

/--
Establishes that the dual of the identity map is the identity map on the dual space:
`I_V' = I_{V'}`.
-/
theorem dual_map_id :
    (LinearMap.id : V →ₗ[F] V).dualMap = LinearMap.id := by
  ext φ v
  calc
    ((LinearMap.id : V →ₗ[F] V).dualMap φ) v = φ ((LinearMap.id : V →ₗ[F] V) v) := rfl
    _ = φ v := rfl
    _ = ((LinearMap.id : Module.Dual F V →ₗ[F] Module.Dual F V) φ) v := rfl

/--
Establishes order-reversal of composition for dual maps: `(S ∘ₗ T)' = T' ∘ₗ S'`.
-/
theorem dual_map_comp
    (S : W →ₗ[F] U)
    (T : V →ₗ[F] W) :
    (S.comp T).dualMap = T.dualMap.comp S.dualMap := by
  ext φ v
  calc
    ((S.comp T).dualMap φ) v = φ ((S.comp T) v) := rfl
    _ = φ (S (T v)) := rfl
    _ = (S.dualMap φ) (T v) := rfl
    _ = (T.dualMap (S.dualMap φ)) v := rfl
    _ = ((T.dualMap.comp S.dualMap) φ) v := rfl

end Proposition2

section Witness

/--
Certifies that the algebraic properties of dual maps hold simultaneously on a concrete
non-degenerate witness over `ℚ` on `Fin 2 → ℚ`, using `T(x₁, x₂) = (x₁ + x₂, 0)`,
`S₁(x₁, x₂) = (0, x₁)`, `S₂(x₁, x₂) = (2x₁, x₂)`, and `a = 2`.
-/
lemma algebraic_properties_of_dual_maps_witness :
    ∃ (T S₁ S₂ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (a : ℚ),
      T ≠ 0 ∧
      a ≠ 0 ∧
      (S₁ + T).dualMap = S₁.dualMap + T.dualMap ∧
      (a • T).dualMap = a • T.dualMap ∧
      (LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)).dualMap = LinearMap.id ∧
      (S₂.comp T).dualMap = T.dualMap.comp S₂.dualMap := by
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x => ![x 0 + x 1, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp
          ring
        · simp
      map_smul' := fun r x => by
        ext i
        fin_cases i
        · simp
          ring
        · simp }
  let S₁ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x => ![0, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  let S₂ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x => ![2 * x 0, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp
          ring
        · simp
      map_smul' := fun r x => by
        ext i
        fin_cases i
        · simp
          ring
        · simp }
  refine ⟨T, S₁, S₂, 2, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro hT
    have h0 := congr_fun (congr_arg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) => f ![1, 0]) hT) 0
    norm_num [T] at h0
  · exact dual_map_add S₁ T
  · exact dual_map_smul 2 T
  · exact dual_map_id
  · exact dual_map_comp S₂ T

end Witness

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_zero_of_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_zero_of_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_linear

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_id

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_comp

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.algebraic_properties_of_dual_maps_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algebraic_properties_of_dual_maps_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
