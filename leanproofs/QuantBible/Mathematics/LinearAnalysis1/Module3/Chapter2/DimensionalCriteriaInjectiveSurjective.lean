-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 2
# Target: Propositions 1 and 2: Dimensional Criteria for Injective and Surjective Maps
# Markdown Proof:
  [[Proof of Dimensional Criteria for Existence of Injective and Surjective Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3B (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: The Markdown statement specifies F in {R, C}.
  The Lean formalization states both propositions over an arbitrary field `[Field 𝔽]`,
  which specializes immediately to both $\mathbb{R}$ and $\mathbb{C}$.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[Module.Finite 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`, `[Module.Finite 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Module.Finite 𝔽 W]

-- Zone 5: Primary Target Theorems (Multi-Proposition Layout)

section Proposition1

/--
Characterizes the existence of an injective linear map between finite-dimensional
vector spaces over a field by the dimension inequality $\dim V \le \dim W$.
-/
theorem proposition_1 :
    (∃ T : V →ₗ[𝔽] W, Function.Injective T) ↔ Module.finrank 𝔽 V ≤ Module.finrank 𝔽 W := by
  constructor
  · -- Forward direction: an injective linear map implies dim V ≤ dim W.
    rintro ⟨T, h_inj⟩
    exact LinearMap.finrank_le_finrank_of_injective h_inj
  · -- Converse direction: construct an injective linear map using bases.
    intro h_le
    let bV := Module.finBasis 𝔽 V
    let bW := Module.finBasis 𝔽 W
    let f : Fin (Module.finrank 𝔽 V) → W := fun i => bW (Fin.castLE h_le i)
    let T : V →ₗ[𝔽] W := bV.constr 𝔽 f
    refine ⟨T, ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h_tv : T v = 0 := LinearMap.mem_ker.mp hv
    have h_expand : v = ∑ i, bV.repr v i • bV i := (bV.sum_repr v).symm
    have h_sum_zero : ∑ i, bV.repr v i • bW (Fin.castLE h_le i) = 0 := by
      calc
        ∑ i, bV.repr v i • bW (Fin.castLE h_le i)
            = ∑ i, bV.repr v i • T (bV i) := by
                refine Finset.sum_congr rfl ?_
                intro i _
                simp [T, f]
        _ = T (∑ i, bV.repr v i • bV i) := by
                rw [map_sum]
                refine Finset.sum_congr rfl ?_
                intro i _
                rw [map_smul]
        _ = T v := by rw [← h_expand]
        _ = 0 := h_tv
    have h_lin_ind : LinearIndependent 𝔽 (fun i : Fin (Module.finrank 𝔽 V) =>
        bW (Fin.castLE h_le i)) :=
      bW.linearIndependent.comp (Fin.castLE h_le) (Fin.castLE_injective h_le)
    have h_coeffs_zero : ∀ i, bV.repr v i = 0 :=
      (Fintype.linearIndependent_iff.mp h_lin_ind) (fun i => bV.repr v i) h_sum_zero
    calc
      v = ∑ i, bV.repr v i • bV i := h_expand
      _ = ∑ i : Fin (Module.finrank 𝔽 V), (0 : 𝔽) • bV i := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [h_coeffs_zero i]
      _ = 0 := by simp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses and conclusion of `proposition_1` are jointly
satisfied by the identity map on $\mathbb{R}^2$, a non-trivial finite-dimensional
vector space.
-/
lemma proposition_1_witness :
    Nontrivial (Fin 2 → ℝ) ∧
    Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
    Module.finrank ℝ (Fin 2 → ℝ) ≤ Module.finrank ℝ (Fin 2 → ℝ) ∧
    ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), Function.Injective T := by
  refine ⟨inferInstance, by rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2))]; simp,
    le_rfl, LinearMap.id, Function.injective_id⟩

end Proposition1

section Proposition2

/--
Characterizes the existence of a surjective linear map between finite-dimensional
vector spaces over a field by the dimension inequality $\dim W \le \dim V$.
-/
theorem proposition_2 :
    (∃ T : V →ₗ[𝔽] W, Function.Surjective T) ↔ Module.finrank 𝔽 W ≤ Module.finrank 𝔽 V := by
  constructor
  · -- Forward direction: a surjective linear map implies dim W ≤ dim V.
    rintro ⟨T, h_surj⟩
    have h_range_top : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr h_surj
    have h_dim_le : Module.finrank 𝔽 (LinearMap.range T) ≤ Module.finrank 𝔽 V :=
      LinearMap.finrank_range_le T
    rw [h_range_top, finrank_top] at h_dim_le
    exact h_dim_le
  · -- Converse direction: map the first m basis vectors of V onto the basis of W.
    intro h_le
    let bV := Module.finBasis 𝔽 V
    let bW := Module.finBasis 𝔽 W
    let g : Fin (Module.finrank 𝔽 V) → W :=
      fun i => if h : i.val < Module.finrank 𝔽 W then bW ⟨i.val, h⟩ else 0
    let T : V →ₗ[𝔽] W := bV.constr 𝔽 g
    refine ⟨T, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply le_antisymm le_top
    rw [← bW.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨bV (Fin.castLE h_le j), ?_⟩
    rw [Module.Basis.constr_basis]
    simp [g]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses and conclusion of `proposition_2` are jointly
satisfied by the identity map on $\mathbb{R}^2$, a non-trivial finite-dimensional
vector space.
-/
lemma proposition_2_witness :
    Nontrivial (Fin 2 → ℝ) ∧
    Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
    Module.finrank ℝ (Fin 2 → ℝ) ≤ Module.finrank ℝ (Fin 2 → ℝ) ∧
    ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), Function.Surjective T := by
  refine ⟨inferInstance, by rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2))]; simp,
    le_rfl, LinearMap.id, Function.surjective_id⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.proposition_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.proposition_1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.proposition_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.proposition_2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
