-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Proposition 1 & Proposition 2:
  Dichotomy of Linear Functionals and Dimension of the Dual Space
# Markdown Proof: [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]]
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

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a zero linear functional over a field is not surjective, since `1 ≠ 0`.
-/
private lemma zero_functional_not_surjective
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    ¬ Function.Surjective (0 : Module.Dual F V) := by
  intro h_surj
  obtain ⟨v, hv⟩ := h_surj (1 : F)
  have h_zero : (0 : Module.Dual F V) v = 0 := rfl
  rw [h_zero] at hv
  exact zero_ne_one hv

-- Zone 5: Primary Target Theorems
/--
**Proposition 1 (Dichotomy of Linear Functionals):**
Every linear functional `φ : Module.Dual F V` on a vector space `V` over a field `F`
is either surjective or the zero map, and never both.
-/
theorem linear_functional_dichotomy
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : Module.Dual F V) :
    (Function.Surjective φ ∨ φ = 0) ∧ ¬ (Function.Surjective φ ∧ φ = 0) := by
  constructor
  · by_cases h_zero : φ = 0
    · exact Or.inr h_zero
    · left
      have h_exists : ∃ u : V, φ u ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply h_zero
        ext u
        exact h_all u
      obtain ⟨u, hu⟩ := h_exists
      intro lam
      refine ⟨(lam * (φ u)⁻¹) • u, ?_⟩
      calc
        φ ((lam * (φ u)⁻¹) • u) = (lam * (φ u)⁻¹) * φ u := by
          rw [map_smul, smul_eq_mul]
        _ = lam * ((φ u)⁻¹ * φ u) := mul_assoc lam (φ u)⁻¹ (φ u)
        _ = lam * 1 := by rw [inv_mul_cancel₀ hu]
        _ = lam := mul_one lam
  · rintro ⟨h_surj, h_zero⟩
    rw [h_zero] at h_surj
    exact zero_functional_not_surjective h_surj

/--
**Proposition 2 (Dimension of the Dual Space):**
If `V` is a finite-dimensional vector space over a field `F`, then its dual space
`Module.Dual F V` is finite-dimensional and satisfies
`Module.finrank F (Module.Dual F V) = Module.finrank F V`.
-/
theorem finrank_dual_eq_finrank
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] :
    Module.Finite F (Module.Dual F V) ∧
    Module.finrank F (Module.Dual F V) = Module.finrank F V := by
  refine ⟨inferInstance, ?_⟩
  exact Subspace.dual_finrank_eq

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `V = Fin 2 → ℝ` with `φ(x₁, x₂) = x₁` is a non-degenerate witness
satisfying both Proposition 1 and Proposition 2 simultaneously.
-/
lemma dichotomy_and_dim_dual_witness :
    let φ : Module.Dual ℝ (Fin 2 → ℝ) := LinearMap.proj 0
    φ ≠ 0 ∧
    Function.Surjective φ ∧
    Module.finrank ℝ (Module.Dual ℝ (Fin 2 → ℝ)) = 2 ∧
    Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
  intro φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h_zero
    have h_eval : φ (fun _ => 1) = 0 := by rw [h_zero]; rfl
    exact one_ne_zero h_eval
  · intro lam
    refine ⟨fun _ => lam, ?_⟩
    rfl
  · rw [(finrank_dual_eq_finrank (F := ℝ) (V := Fin 2 → ℝ)).2]
    exact Module.finrank_fin_fun ℝ
  · exact Module.finrank_fin_fun ℝ

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.linear_functional_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_functional_dichotomy

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_dual_eq_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_dual_eq_finrank

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dichotomy_and_dim_dual_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dichotomy_and_dim_dual_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
