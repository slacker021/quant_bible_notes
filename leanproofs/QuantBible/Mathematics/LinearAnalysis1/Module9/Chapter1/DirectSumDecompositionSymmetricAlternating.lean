import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants, Chapter 1
# Target: Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts
# Markdown Proof:
  [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed. (2024), Chapter 9;
  standard finite-dimensional bilinear form decomposition.
# Signature Fidelity Note: Generalized from `F ∈ {ℝ, ℂ}` to any field `F` with `(2 : F) ≠ 0`.
  Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, and
  `[FiniteDimensional F V]` (for dimension formulas).
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter1

section Definitions

variable (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]

/--
Submodule of symmetric bilinear forms on `V` over `F`, consisting of all bilinear
forms `β` satisfying `β u w = β w u` for all `u, w : V`.

**Reference:** Standard definition of symmetric bilinear forms; see the companion
Markdown note.
-/
def symBilinSubmodule : Submodule F (LinearMap.BilinForm F V) where
  carrier := {β | ∀ u w : V, β u w = β w u}
  zero_mem' := by
    intro u w
    simp
  add_mem' := by
    intro β₁ β₂ h₁ h₂ u w
    simp [h₁ u w, h₂ u w]
  smul_mem' := by
    intro c β h u w
    simp [h u w]

/--
Submodule of alternating bilinear forms on `V` over `F`, consisting of all bilinear
forms `β` satisfying `β v v = 0` for all `v : V`.

**Reference:** Standard definition of alternating bilinear forms; see the companion
Markdown note.
-/
def altBilinSubmodule : Submodule F (LinearMap.BilinForm F V) where
  carrier := {β | ∀ v : V, β v v = 0}
  zero_mem' := by
    intro v
    simp
  add_mem' := by
    intro β₁ β₂ h₁ h₂ v
    simp [h₁ v, h₂ v]
  smul_mem' := by
    intro c β h v
    simp [h v]

end Definitions

section HelperLemmas

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/--
An alternating bilinear form is antisymmetric: `β u w = -β w u` for all `u, w : V`.
-/
private lemma alt_antisymm (β : LinearMap.BilinForm F V) (h_alt : β ∈ altBilinSubmodule F V)
    (u w : V) : β u w = -β w u := by
  have h_diag : β (u + w) (u + w) = 0 := h_alt (u + w)
  have h_exp : β (u + w) (u + w) = β u u + β u w + β w u + β w w := by
    simp [map_add, LinearMap.add_apply]
    ring
  rw [h_alt u, h_alt w] at h_exp
  have h_sum : β u w + β w u = 0 := by
    calc
      β u w + β w u = 0 + β u w + β w u + 0 := by ring
      _ = β (u + w) (u + w) := h_exp.symm
      _ = 0 := h_diag
  exact eq_neg_of_add_eq_zero_left h_sum

end HelperLemmas

section MainTheorems

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/--
Every bilinear form over a field of characteristic different from `2` decomposes
as the sum of a symmetric part `(2 : F)⁻¹ • (β + β.flip)` and an alternating part
`(2 : F)⁻¹ • (β - β.flip)`.
-/
theorem bilin_decomp_parts
    (h_char : (2 : F) ≠ 0)
    (β : LinearMap.BilinForm F V) :
    let ρ : LinearMap.BilinForm F V := (2 : F)⁻¹ • (β + β.flip)
    let α : LinearMap.BilinForm F V := (2 : F)⁻¹ • (β - β.flip)
    ρ ∈ symBilinSubmodule F V ∧ α ∈ altBilinSubmodule F V ∧ ρ + α = β := by
  refine ⟨?_, ?_, ?_⟩
  · intro u w
    simp [LinearMap.BilinForm.flip_apply]
    ring
  · intro v
    simp [LinearMap.BilinForm.flip_apply]
  · ext u w
    simp [LinearMap.BilinForm.flip_apply]
    field_simp [h_char]
    ring

/--
The space of bilinear forms over a field of characteristic different from `2`
decomposes as an internal direct sum `V⁽²⁾ = V⁽²⁾_sym ⊕ V⁽²⁾_alt`, expressed via
`IsCompl (symBilinSubmodule F V) (altBilinSubmodule F V)`.
-/
theorem direct_sum_sym_alt
    (h_char : (2 : F) ≠ 0) :
    IsCompl (symBilinSubmodule F V) (altBilinSubmodule F V) := by
  constructor
  · -- Disjointness: sym ⊓ alt = ⊥.
    rw [Submodule.disjoint_def]
    intro β h_sym h_alt
    ext u w
    have h1 : β u w = β w u := h_sym u w
    have h2 : β u w = -β w u := alt_antisymm β h_alt u w
    have h_two : (2 : F) * β u w = 0 := by
      calc
        (2 : F) * β u w = β u w + β u w := by ring
        _ = β w u + (-β w u) := by rw [h1] at *; rw [← h2]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h_two).resolve_left h_char
  · -- Codisjointness: sym ⊔ alt = ⊤.
    rw [codisjoint_iff, eq_top_iff]
    intro β _
    obtain ⟨h_sym, h_alt, h_sum⟩ := bilin_decomp_parts h_char β
    rw [← h_sum]
    exact Submodule.add_mem_sup h_sym h_alt

end MainTheorems

section NonVacuityWitness

/--
Explicit non-vacuity and non-degeneracy witness on `V = Fin 2 → ℝ`: there exist a
nonzero symmetric bilinear form `ρ₀` and a nonzero alternating bilinear form `α₀`
satisfying the direct-sum decomposition hypotheses.
-/
lemma direct_sum_sym_alt_witness :
    (2 : ℝ) ≠ 0 ∧
    IsCompl (symBilinSubmodule ℝ (Fin 2 → ℝ)) (altBilinSubmodule ℝ (Fin 2 → ℝ)) ∧
    (∃ ρ ∈ symBilinSubmodule ℝ (Fin 2 → ℝ), ρ ≠ 0) ∧
    (∃ α ∈ altBilinSubmodule ℝ (Fin 2 → ℝ), α ≠ 0) := by
  have h_char : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨h_char, direct_sum_sym_alt h_char, ?_, ?_⟩
  · let ρ₀ : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
      LinearMap.mk₂ ℝ (fun u w => u 0 * w 0)
        (by intro u₁ u₂ w; simp; ring)
        (by intro c u w; simp; ring)
        (by intro u w₁ w₂; simp; ring)
        (by intro c u w; simp; ring)
    refine ⟨ρ₀, ?_, ?_⟩
    · intro u w
      change u 0 * w 0 = w 0 * u 0
      ring
    · intro h_zero
      have h_eval : ρ₀ (Pi.single 0 1) (Pi.single 0 1) = 0 := by
        rw [h_zero]
        simp
      have h_one : ρ₀ (Pi.single 0 1) (Pi.single 0 1) = 1 := by
        change (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0 * (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0 = 1
        simp
      linarith
  · let α₀ : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
      LinearMap.mk₂ ℝ (fun u w => u 0 * w 1 - u 1 * w 0)
        (by intro u₁ u₂ w; simp; ring)
        (by intro c u w; simp; ring)
        (by intro u w₁ w₂; simp; ring)
        (by intro c u w; simp; ring)
    refine ⟨α₀, ?_, ?_⟩
    · intro v
      change v 0 * v 1 - v 1 * v 0 = 0
      ring
    · intro h_zero
      have h_eval : α₀ (Pi.single 0 1) (Pi.single 1 1) = 0 := by
        rw [h_zero]
        simp
      have h_one : α₀ (Pi.single 0 1) (Pi.single 1 1) = 1 := by
        change (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0 * (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1 -
          (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1 * (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0 = 1
        simp
      linarith

end NonVacuityWitness

section AxiomChecks

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.bilin_decomp_parts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bilin_decomp_parts

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.direct_sum_sym_alt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_sym_alt

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.direct_sum_sym_alt_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_sym_alt_witness

end AxiomChecks

end QuantBible.LinearAnalysis1.Module9.Chapter1
