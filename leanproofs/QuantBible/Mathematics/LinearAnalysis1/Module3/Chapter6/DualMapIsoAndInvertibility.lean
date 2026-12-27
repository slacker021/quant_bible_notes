-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Propositions 1–3: Dual-Map Isomorphism and Invertibility Correspondence
# Markdown Proof: [[Proof of Dual-Map Isomorphism and Invertibility Correspondence]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 3.118 & 3.119
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary field `F` (specializing cleanly to `ℝ` and `ℂ`), with `W` finite-dimensional and `V`
  arbitrary in Proposition 1, and both `V` and `W` finite-dimensional in Propositions 2 and 3.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[AddCommGroup W]`, `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

private lemma exists_dual_eq_one {X : Type*} [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] (x : X) (hx : x ≠ 0) :
    ∃ φ : Module.Dual F X, φ x = 1 := by
  let b := Module.finBasis F X
  have hne : b.repr x ≠ 0 := fun h => hx (b.repr.injective (by simpa using h))
  have ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by ext i; exact hall i)
  refine ⟨(b.repr x i)⁻¹ • b.coord i, ?_⟩
  simp [inv_mul_cancel₀ hi]

section Proposition1

/--
Establishes that for a finite-dimensional space `W` and an arbitrary space `V` over `F`,
a linear map `T : V →ₗ[F] W` has zero dual map if and only if `T` itself is the zero map.
-/
theorem dual_map_eq_zero_iff
    [FiniteDimensional F W]
    (T : V →ₗ[F] W) :
    T.dualMap = 0 ↔ T = 0 := by
  constructor
  · intro hT'
    by_contra hT
    have h_exists : ∃ v : V, T v ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hT
      ext v
      exact h_all v
    obtain ⟨v, hv⟩ := h_exists
    obtain ⟨φ, hφ⟩ := exists_dual_eq_one (F := F) (T v) hv
    have h_zero : (T.dualMap φ) v = 0 := by
      rw [hT']
      rfl
    have h_one : (T.dualMap φ) v = 1 := by
      calc
        (T.dualMap φ) v = φ (T v) := rfl
        _ = 1 := hφ
    rw [h_zero] at h_one
    exact zero_ne_one h_one
  · intro hT
    ext φ v
    calc
      (T.dualMap φ) v = φ (T v) := rfl
      _ = φ ((0 : V →ₗ[F] W) v) := by rw [hT]
      _ = φ 0 := rfl
      _ = 0 := φ.map_zero

end Proposition1

section Proposition2

/--
Establishes the inverse formula `(T')⁻¹ = (T⁻¹)'` for any linear equivalence `e : V ≃ₗ[F] W`.
-/
theorem dual_map_inv_comp_eq_id
    (e : V ≃ₗ[F] W) :
    e.toLinearMap.dualMap.comp e.symm.toLinearMap.dualMap = LinearMap.id ∧
    e.symm.toLinearMap.dualMap.comp e.toLinearMap.dualMap = LinearMap.id := by
  constructor
  · ext φ v
    calc
      (e.toLinearMap.dualMap.comp e.symm.toLinearMap.dualMap) φ v
          = φ (e.symm (e v)) := rfl
      _ = φ v := by rw [e.symm_apply_apply]
      _ = (LinearMap.id : Module.Dual F V →ₗ[F] Module.Dual F V) φ v := rfl
  · ext φ w
    calc
      (e.symm.toLinearMap.dualMap.comp e.toLinearMap.dualMap) φ w
          = φ (e (e.symm w)) := rfl
      _ = φ w := by rw [e.apply_symm_apply]
      _ = (LinearMap.id : Module.Dual F W →ₗ[F] Module.Dual F W) φ w := rfl

/--
Establishes that for finite-dimensional spaces `V` and `W` over `F`, a linear map
`T : V →ₗ[F] W` is bijective (invertible) if and only if its dual map `T.dualMap`
is bijective (invertible).
-/
theorem dual_map_bijective_iff
    [FiniteDimensional F V] [FiniteDimensional F W]
    (T : V →ₗ[F] W) :
    Function.Bijective T.dualMap ↔ Function.Bijective T := by
  constructor
  · intro h_bij
    let e' : Module.Dual F W ≃ₗ[F] Module.Dual F V := LinearEquiv.ofBijective T.dualMap h_bij
    have h_finrank_eq : Module.finrank F V = Module.finrank F W := by
      have hV : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
        Subspace.dual_finrank_eq
      have hW : Module.finrank F (Module.Dual F W) = Module.finrank F W :=
        Subspace.dual_finrank_eq
      have he' : Module.finrank F (Module.Dual F W) = Module.finrank F (Module.Dual F V) :=
        e'.finrank_eq
      omega
    have h_inj : Function.Injective T := by
      intro u v huv
      have hsub : T (u - v) = 0 := by
        rw [T.map_sub, huv, sub_self]
      have hzero : u - v = 0 := by
        by_contra hne
        obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (F := F) (u - v) hne
        obtain ⟨φ, hφ⟩ := h_bij.2 ψ
        have h_eval : ψ (u - v) = 0 := by
          calc
            ψ (u - v) = (T.dualMap φ) (u - v) := by rw [hφ]
            _ = φ (T (u - v)) := rfl
            _ = φ 0 := by rw [hsub]
            _ = 0 := φ.map_zero
        rw [h_eval] at hψ
        exact zero_ne_one hψ
      exact sub_eq_zero.mp hzero
    exact ⟨h_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_finrank_eq).mp h_inj⟩
  · intro h_bij
    let e : V ≃ₗ[F] W := LinearEquiv.ofBijective T h_bij
    have ⟨h_left, h_right⟩ := dual_map_inv_comp_eq_id e
    constructor
    · intro φ₁ φ₂ h
      have h1 := congr_arg e.symm.toLinearMap.dualMap h
      have h1' : (e.symm.toLinearMap.dualMap.comp e.toLinearMap.dualMap) φ₁ =
                 (e.symm.toLinearMap.dualMap.comp e.toLinearMap.dualMap) φ₂ := h1
      rw [h_right] at h1'
      exact h1'
    · intro ψ
      refine ⟨e.symm.toLinearMap.dualMap ψ, ?_⟩
      change (e.toLinearMap.dualMap.comp e.symm.toLinearMap.dualMap) ψ = ψ
      rw [h_left]
      rfl

end Proposition2

section Proposition3

/--
Defines the linear map `Ψ : (V →ₗ[F] W) →ₗ[F] (Module.Dual F W →ₗ[F] Module.Dual F V)`
given by `Ψ(T) = T.dualMap`.
-/
def dualMapLinearMap :
    (V →ₗ[F] W) →ₗ[F] (Module.Dual F W →ₗ[F] Module.Dual F V) where
  toFun T := T.dualMap
  map_add' S T := by
    ext φ v
    calc
      ((S + T).dualMap φ) v = φ (S v + T v) := rfl
      _ = φ (S v) + φ (T v) := φ.map_add (S v) (T v)
      _ = ((S.dualMap + T.dualMap) φ) v := rfl
  map_smul' a T := by
    ext φ v
    calc
      ((a • T).dualMap φ) v = φ (a • T v) := rfl
      _ = a • φ (T v) := φ.map_smul a (T v)
      _ = ((a • T.dualMap) φ) v := rfl

/--
Establishes that for finite-dimensional spaces `V` and `W` over `F`, the dual-map assignment
`T ↦ T.dualMap` is a linear isomorphism from `V →ₗ[F] W` onto
`Module.Dual F W →ₗ[F] Module.Dual F V`.
-/
theorem dual_map_linear_equiv
    [FiniteDimensional F V] [FiniteDimensional F W] :
    Function.Bijective (dualMapLinearMap (F := F) (V := V) (W := W)) := by
  have h_inj : Function.Injective (dualMapLinearMap (F := F) (V := V) (W := W)) := by
    intro S T hST
    have hsub : (S - T).dualMap = 0 := by
      have : dualMapLinearMap (S - T) = 0 := by
        rw [map_sub, hST, sub_self]
      exact this
    have hzero : S - T = 0 := (dual_map_eq_zero_iff (S - T)).mp hsub
    exact sub_eq_zero.mp hzero
  have h_surj : Function.Surjective (dualMapLinearMap (F := F) (V := V) (W := W)) := by
    intro S
    let eV : V ≃ₗ[F] Module.Dual F (Module.Dual F V) := Module.evalEquiv F V
    let eW : W ≃ₗ[F] Module.Dual F (Module.Dual F W) := Module.evalEquiv F W
    refine ⟨eW.symm.toLinearMap.comp (S.dualMap.comp eV.toLinearMap), ?_⟩
    ext φ v
    change (eW.symm (S.dualMap (eV v)) |> φ) = (S φ) v
    have h := eW.apply_symm_apply (S.dualMap (eV v))
    calc
      φ (eW.symm (S.dualMap (eV v)))
          = eW (eW.symm (S.dualMap (eV v))) φ := rfl
      _ = (S.dualMap (eV v)) φ := by rw [h]
      _ = (eV v) (S φ) := rfl
      _ = (S φ) v := rfl
  exact ⟨h_inj, h_surj⟩

end Proposition3

section Witness

/--
Non-degenerate witness satisfying all three propositions simultaneously on `Fin 2 → ℚ`
with `T(x₁, x₂) = (x₁ + x₂, x₂)`: `T ≠ 0`, `T.dualMap ≠ 0`, `T` is bijective, and
`T.dualMap` is bijective.
-/
theorem dual_map_iso_invertibility_witness :
    ∃ T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ),
      T ≠ 0 ∧ T.dualMap ≠ 0 ∧ Function.Bijective T ∧ Function.Bijective T.dualMap := by
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x => ![x 0 + x 1, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [mul_add] }
  have hT_ne : T ≠ 0 := by
    intro h0
    have hval := congr_arg (fun f => f ![1, 0] 0) h0
    norm_num [T] at hval
  have hT'_ne : T.dualMap ≠ 0 := fun h => hT_ne ((dual_map_eq_zero_iff T).mp h)
  have hT_bij : Function.Bijective T := by
    constructor
    · intro x y hxy
      ext i
      have h0 := congr_fun hxy 0
      have h1 := congr_fun hxy 1
      fin_cases i
      · norm_num [T] at h0 h1; dsimp; linarith
      · norm_num [T] at h1; exact h1
    · intro y
      refine ⟨![y 0 - y 1, y 1], ?_⟩
      ext i
      fin_cases i <;> simp [T]
  exact ⟨T, hT_ne, hT'_ne, hT_bij, (dual_map_bijective_iff T).mpr hT_bij⟩

end Witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
