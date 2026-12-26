import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.UniquenessBasisClassification
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Audit File for: UniquenessBasisClassification
# Markdown Proof: [[Proof of Uniqueness of Basis Classification]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Over the field `ZMod 2` where `1 + 1 = 0`, the one-dimensional vector space `ZMod 2`
-- is nontrivial yet possesses a unique finite basis `[1]`, proving that the premise
-- `1 + 1 ≠ 0` (which holds over `ℝ` and `ℂ`) is genuinely necessary.
/--
Demonstrates that dropping the premise `1 + 1 ≠ 0` yields a counterexample over `ZMod 2`:
`ZMod 2` over itself is nontrivial (`1 ≠ 0`) yet has a unique finite basis `[1]`.
-/
lemma uniqueness_of_basis_classification_sensitivity_counterexample :
    (∃! b : List (ZMod 2), IsFiniteBasis (ZMod 2) b) ∧
      ¬ (∀ v : ZMod 2, v = 0) := by
  constructor
  · refine ⟨[(1 : ZMod 2)], ?_, ?_⟩
    · constructor
      · rw [Fintype.linearIndependent_iff]
        intro g hg i
        fin_cases i
        simpa using hg
      · apply le_antisymm le_top
        intro x _
        have h1 : (1 : ZMod 2) ∈ Submodule.span (ZMod 2) {v : ZMod 2 | v ∈ [(1 : ZMod 2)]} :=
          Submodule.subset_span (by simp)
        have hx : x • (1 : ZMod 2) ∈ Submodule.span (ZMod 2) {v : ZMod 2 | v ∈ [(1 : ZMod 2)]} :=
          Submodule.smul_mem _ x h1
        simp only [smul_eq_mul, mul_one] at hx
        exact hx
    · intro b hb
      cases b with
      | nil =>
        have h0 := (is_finite_basis_nil_iff (ZMod 2) (ZMod 2)).mp hb 1
        exact absurd h0 (by decide)
      | cons v₁ rest =>
        have hv1_ne : v₁ ≠ 0 := by
          intro h_zero
          let g : Fin (v₁ :: rest).length → ZMod 2 := fun i => if i.val = 0 then 1 else 0
          have h_sum : ∑ i : Fin (v₁ :: rest).length, g i • (v₁ :: rest)[i] = 0 := by
            dsimp only [List.length_cons]
            rw [Fin.sum_univ_succ]
            simp [g, h_zero]
          have h_g0 := (Fintype.linearIndependent_iff.mp hb.1) g h_sum
            ⟨0, Nat.zero_lt_succ rest.length⟩
          simp [g] at h_g0
        have hv1_eq : v₁ = 1 := by
          fin_cases v₁
          · exact absurd rfl hv1_ne
          · rfl
        cases rest with
        | nil => simp [hv1_eq]
        | cons v₂ rest₂ =>
          exfalso
          have hv2_ne : v₂ ≠ 0 := by
            intro h_zero
            let g : Fin (v₁ :: v₂ :: rest₂).length → ZMod 2 :=
              fun i => if i.val = 1 then 1 else 0
            have h_sum : ∑ i : Fin (v₁ :: v₂ :: rest₂).length,
                g i • (v₁ :: v₂ :: rest₂)[i] = 0 := by
              dsimp only [List.length_cons]
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              simp [g, h_zero]
            have h_g1 := (Fintype.linearIndependent_iff.mp hb.1) g h_sum
              ⟨1, by simp⟩
            simp [g] at h_g1
          have hv2_eq : v₂ = 1 := by
            fin_cases v₂
            · exact absurd rfl hv2_ne
            · rfl
          let g : Fin (v₁ :: v₂ :: rest₂).length → ZMod 2 :=
            fun i => if i.val = 0 ∨ i.val = 1 then 1 else 0
          have h_sum : ∑ i : Fin (v₁ :: v₂ :: rest₂).length,
              g i • (v₁ :: v₂ :: rest₂)[i] = 0 := by
            dsimp only [List.length_cons]
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            have h_tail : ∑ x : Fin rest₂.length,
                g x.succ.succ • (v₁ :: v₂ :: rest₂)[x.succ.succ] = 0 := by
              apply Finset.sum_eq_zero
              intro x _
              simp [g]
            simp only [g, hv1_eq, hv2_eq, List.length_cons, Fin.getElem_fin,
              Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, smul_eq_mul,
              Fin.succ_zero_eq_one, Nat.one_mod, List.getElem_cons_succ, Fin.val_succ,
              true_or, or_true, ↓reduceIte, mul_one,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or] at h_tail ⊢
            rw [h_tail, add_zero]
            decide
          have h_g0 := (Fintype.linearIndependent_iff.mp hb.1) g h_sum
            ⟨0, by simp⟩
          simp [g] at h_g0
  · intro h_all
    exact absurd (h_all 1) (by decide)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V]
    (h_two_ne_zero : (1 : 𝔽) + 1 ≠ 0) : True := by
  have _ := h_two_ne_zero
  fail_if_success
    (have _ : ¬ ((∃! b : List V, IsFiniteBasis 𝔽 b) ↔ ∀ v : V, v = 0) := by aesop)
  fail_if_success
    (have _ : ¬ ((∃! b : List V, IsFiniteBasis 𝔽 b) ↔ ∀ v : V, v = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks.uniqueness_of_basis_classification_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_basis_classification_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.Checks
