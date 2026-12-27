-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Proposition 1 & Proposition 2:
  Natural Isomorphism with the Double Dual Space
# Markdown Proof: [[Proof of Natural Isomorphism with the Double Dual Space]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3F (Duality) (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to any field `F` (which includes `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, and `[FiniteDimensional F V]` (in Proposition 2).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Shared ambient spaces and canonical typeclasses only
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

section Proposition1

/--
**Proposition 1 (Well-Definedness and Linearity of `Λ`):**
For any vector space `V` over a field `F`, the evaluation map
`Λ = Module.Dual.eval F V : V →ₗ[F] Module.Dual F (Module.Dual F V)` defined by
`(Λ v) φ = φ v` is well-defined (each `Λ v` is linear in `φ`) and linear in `v`.
-/
theorem eval_double_dual_linear :
    (∀ (v : V) (φ ψ : Module.Dual F V),
      Module.Dual.eval F V v (φ + ψ) =
      Module.Dual.eval F V v φ + Module.Dual.eval F V v ψ) ∧
    (∀ (v : V) (a : F) (φ : Module.Dual F V),
      Module.Dual.eval F V v (a • φ) =
      a • Module.Dual.eval F V v φ) ∧
    (∀ (u v : V),
      Module.Dual.eval F V (u + v) =
      Module.Dual.eval F V u + Module.Dual.eval F V v) ∧
    (∀ (a : F) (v : V),
      Module.Dual.eval F V (a • v) =
      a • Module.Dual.eval F V v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v φ ψ
    rfl
  · intro v a φ
    rfl
  · intro u v
    ext φ
    exact φ.map_add u v
  · intro a v
    ext φ
    exact φ.map_smul a v

/--
**Proposition 1 (Naturality of `Λ`):**
For any vector space `V` over a field `F` and any linear operator `T : V →ₗ[F] V`,
the double dual map `T''` commutes with the canonical evaluation map `Λ`:
`T''.comp Λ = Λ.comp T`.
-/
theorem eval_double_dual_naturality
    (T : V →ₗ[F] V) :
    T.dualMap.dualMap.comp (Module.Dual.eval F V) =
    (Module.Dual.eval F V).comp T := by
  ext v φ
  calc
    ((T.dualMap.dualMap.comp (Module.Dual.eval F V)) v) φ
        = (T.dualMap.dualMap (Module.Dual.eval F V v)) φ := rfl
    _ = (Module.Dual.eval F V v) (T.dualMap φ) := rfl
    _ = (T.dualMap φ) v := rfl
    _ = φ (T v) := rfl
    _ = (Module.Dual.eval F V (T v)) φ := rfl
    _ = ((Module.Dual.eval F V).comp T v) φ := rfl

end Proposition1

section Proposition2

/--
**Proposition 2 (Natural Isomorphism with the Double Dual Space):**
If `V` is a finite-dimensional vector space over a field `F`, then the canonical evaluation
map `Λ = Module.Dual.eval F V : V →ₗ[F] Module.Dual F (Module.Dual F V)` is bijective
(hence a linear isomorphism), and `Module.finrank F V'' = Module.finrank F V`.
-/
theorem eval_double_dual_is_iso
    [FiniteDimensional F V] :
    Function.Bijective (Module.Dual.eval F V) ∧
    Module.finrank F (Module.Dual F (Module.Dual F V)) = Module.finrank F V := by
  have h_eq : Module.finrank F (Module.Dual F (Module.Dual F V)) = Module.finrank F V := by
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]
  refine ⟨?_, h_eq⟩
  exact (Module.evalEquiv F V).bijective

end Proposition2

section Witness

/--
Certifies that `V = Fin 2 → ℝ` with `T(x₁, x₂) = (2x₁, x₁ + x₂)` is a non-degenerate
witness satisfying both Proposition 1 (naturality) and Proposition 2 (bijectivity of `Λ`)
simultaneously.
-/
lemma natural_iso_double_dual_witness :
    ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      T ≠ 0 ∧
      Function.Bijective (Module.Dual.eval ℝ (Fin 2 → ℝ)) ∧
      T.dualMap.dualMap.comp (Module.Dual.eval ℝ (Fin 2 → ℝ)) =
        (Module.Dual.eval ℝ (Fin 2 → ℝ)).comp T := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![2 * x 0, x 0 + x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp; ring
        · simp; ring
      map_smul' := fun r x => by
        ext i
        fin_cases i
        · simp; ring
        · simp; ring }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro hT
    have h0 := congr_fun (congr_arg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f ![1, 0]) hT) 0
    norm_num [T] at h0
  · exact (eval_double_dual_is_iso (F := ℝ) (V := Fin 2 → ℝ)).1
  · exact eval_double_dual_naturality T

end Witness

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.eval_double_dual_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_double_dual_linear

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.eval_double_dual_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_double_dual_naturality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.eval_double_dual_is_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_double_dual_is_iso

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.natural_iso_double_dual_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms natural_iso_double_dual_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
