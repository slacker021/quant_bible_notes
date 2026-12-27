-- Zone 1: Targeted Imports
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ComputeDegree

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 4 - Polynomials / Chapter 1
# Target: Dimension and Basis of Polynomial Quotient Spaces
# Markdown Proof: [[Proof of Dimension and Basis of Polynomial Quotient Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 4 (978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from ℝ and ℂ to an arbitrary field `F` via Mathlib's canonical `Polynomial F`,
  the principal ideal `Ideal.span {p}` (whose carrier is `{p * q | q ∈ Polynomial F}`),
  and the quotient vector space `Polynomial F ⧸ Ideal.span {p}`.
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

variable {F : Type*} [Field F]

-- Zone 3: Private Helper Lemmas

private lemma ideal_span_eq_monic_span
    (p : Polynomial F)
    (h_p : p ≠ 0) :
    Ideal.span ({p} : Set (Polynomial F)) =
      Ideal.span ({C p.leadingCoeff⁻¹ * p} : Set (Polynomial F)) := by
  have h_lc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h_p
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    refine ⟨C p.leadingCoeff, ?_⟩
    rw [mul_comm (C p.leadingCoeff⁻¹) p, mul_assoc, ← C_mul, inv_mul_cancel₀ h_lc, C_1, mul_one]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    refine ⟨C p.leadingCoeff⁻¹, ?_⟩
    rw [mul_comm]

private lemma monic_of_inv_leadingCoeff_mul
    (p : Polynomial F)
    (h_p : p ≠ 0) :
    (C p.leadingCoeff⁻¹ * p).Monic := by
  have h_lc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h_p
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ h_lc]

private lemma natDegree_inv_leadingCoeff_mul
    (p : Polynomial F)
    (h_p : p ≠ 0) :
    (C p.leadingCoeff⁻¹ * p).natDegree = p.natDegree := by
  have h_lc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h_p
  have h_inv : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero h_lc
  rw [natDegree_C_mul h_inv]

-- Zone 5: Primary Target Theorems

section BasisAndDimension

/--
The family `i ↦ mk (X ^ (i : ℕ))` for `i : Fin p.natDegree` is linearly independent
over `F` in the quotient space `Polynomial F ⧸ Ideal.span {p}`.
-/
theorem polynomial_quotient_linearIndependent
    (p : Polynomial F)
    (h_p : p ≠ 0) :
    LinearIndependent F
      (fun i : Fin p.natDegree =>
        Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) (X ^ (i : ℕ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c h_sum
  have h_mk :
      Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F)))
        (∑ i : Fin p.natDegree, C (c i) * X ^ (i : ℕ)) = 0 := by
    rw [map_sum]
    convert h_sum using 2 with i
    rw [← Polynomial.smul_eq_C_mul]
    rfl
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h_mk
  rcases h_mk with ⟨q, h_q⟩
  set r : Polynomial F := ∑ i : Fin p.natDegree, C (c i) * X ^ (i : ℕ)
  have h_r_zero : r = 0 := by
    by_contra h_r_ne
    have h_deg_lt : r.degree < p.degree := by
      have h_le : ∀ i ∈ (Finset.univ : Finset (Fin p.natDegree)),
          (C (c i) * X ^ (i : ℕ)).degree < p.degree := by
        intro i _
        by_cases h_ci : c i = 0
        · rw [h_ci, C_0, zero_mul, degree_zero]
          exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp h_p)
        · rw [degree_C_mul h_ci, degree_X_pow, degree_eq_natDegree h_p]
          exact WithBot.coe_lt_coe.mpr i.isLt
      exact (Polynomial.degree_sum_le _ _).trans_lt (by
        rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp h_p))]
        exact h_le)
    have h_q_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at h_q
      exact h_r_ne h_q
    have h_deg_ge : p.degree ≤ (p * q).degree := by
      rw [degree_mul]
      have h_q_bot : q.degree ≠ ⊥ := mt degree_eq_bot.mp h_q_ne
      rw [degree_eq_natDegree h_p, degree_eq_natDegree h_q_ne]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
    rw [← h_q] at h_deg_ge
    exact not_lt_of_ge h_deg_ge h_deg_lt
  intro i
  have h_coeff : r.coeff (i : ℕ) = 0 := by rw [h_r_zero, coeff_zero]
  have h_sum_coeff :
      r.coeff (i : ℕ) = c i := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
    · intro j _ h_ji
      simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow,
        show (i : ℕ) ≠ (j : ℕ) from fun h => h_ji (Fin.ext h.symm)]
    · intro h_abs
      exact absurd (Finset.mem_univ i) h_abs
  rw [← h_sum_coeff, h_coeff]

/--
The family `i ↦ mk (X ^ (i : ℕ))` for `i : Fin p.natDegree` spans
the quotient space `Polynomial F ⧸ Ideal.span {p}` over `F`.
-/
theorem polynomial_quotient_span
    (p : Polynomial F)
    (h_p : p ≠ 0) :
    ⊤ ≤ Submodule.span F
      (Set.range (fun i : Fin p.natDegree =>
        Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) (X ^ (i : ℕ)))) := by
  intro x _
  refine Quotient.inductionOn x ?_
  intro f
  set p' : Polynomial F := C p.leadingCoeff⁻¹ * p
  have h_monic : p'.Monic := monic_of_inv_leadingCoeff_mul p h_p
  have h_deg_eq : p'.natDegree = p.natDegree := natDegree_inv_leadingCoeff_mul p h_p
  have h_ideal : Ideal.span ({p} : Set (Polynomial F)) = Ideal.span ({p'} : Set (Polynomial F)) :=
    ideal_span_eq_monic_span p h_p
  set r : Polynomial F := f %ₘ p'
  have h_mk_eq :
      Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) f =
        Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) r := by
    rw [Ideal.Quotient.eq, h_ideal, Ideal.mem_span_singleton]
    refine ⟨f /ₘ p', ?_⟩
    exact (sub_eq_of_eq_add' (Polynomial.modByMonic_add_div f p').symm)
  change Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) f ∈ _
  rw [h_mk_eq]
  have h_r_expand : r = ∑ i : Fin p.natDegree, C (r.coeff (i : ℕ)) * X ^ (i : ℕ) := by
    ext k
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
    by_cases h_k : k < p.natDegree
    · rw [Finset.sum_eq_single ⟨k, h_k⟩]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro j _ h_jk
        have h_ne : k ≠ (j : ℕ) := fun h => h_jk (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, h_ne]
      · intro h_abs
        exact absurd (Finset.mem_univ _) h_abs
    · rw [Finset.sum_eq_zero]
      · have h_zero : r.coeff k = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          have h_deg_r : r.degree < p'.degree := Polynomial.degree_modByMonic_lt f h_monic
          rw [degree_eq_natDegree h_monic.ne_zero, h_deg_eq] at h_deg_r
          exact h_deg_r.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt h_k))
        exact h_zero
      · intro j _
        have h_ne : k ≠ (j : ℕ) := by omega
        simp [coeff_C_mul, coeff_X_pow, h_ne]
  rw [h_r_expand, map_sum]
  refine Submodule.sum_mem _ ?_
  intro i _
  have h_smul :
      Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F)))
        (C (r.coeff (i : ℕ)) * X ^ (i : ℕ)) =
      r.coeff (i : ℕ) •
        Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) (X ^ (i : ℕ)) := by
    rw [← Polynomial.smul_eq_C_mul]
    rfl
  rw [h_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/--
The canonical power basis `i ↦ mk (X ^ (i : ℕ))` for `i : Fin p.natDegree`
of the polynomial quotient space `Polynomial F ⧸ Ideal.span {p}` over `F`.
-/
noncomputable def polynomial_quotient_basis
    (p : Polynomial F)
    (h_p : p ≠ 0) :
    Module.Basis (Fin p.natDegree) F (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) :=
  Module.Basis.mk
    (polynomial_quotient_linearIndependent p h_p)
    (polynomial_quotient_span p h_p)

/--
The basis vector at index `i : Fin p.natDegree` equals `mk (X ^ (i : ℕ))`.
-/
theorem polynomial_quotient_basis_apply
    (p : Polynomial F)
    (h_p : p ≠ 0)
    (i : Fin p.natDegree) :
    polynomial_quotient_basis p h_p i =
      Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) (X ^ (i : ℕ)) := by
  exact Module.Basis.mk_apply
    (polynomial_quotient_linearIndependent p h_p)
    (polynomial_quotient_span p h_p)
    i

/--
For any nonzero polynomial `p : Polynomial F`, the quotient space
`Polynomial F ⧸ Ideal.span {p}` has finite `F`-dimension equal to `p.natDegree`.
-/
theorem finrank_polynomial_quotient
    (p : Polynomial F)
    (h_p : p ≠ 0) :
    Module.finrank F (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) = p.natDegree := by
  rw [Module.finrank_eq_card_basis (polynomial_quotient_basis p h_p), Fintype.card_fin]

end BasisAndDimension

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the dimension and basis theorems are jointly instantiated by the
non-degenerate witness `p(X) = X^2 + 1` over `ℚ`, giving dimension `2` with
basis `mk 1, mk X`.
-/
lemma polynomial_quotient_witness :
    ∃ (p : Polynomial ℚ) (h_p : p ≠ 0) (h_deg : p.natDegree = 2),
      Module.finrank ℚ (Polynomial ℚ ⧸ Ideal.span ({p} : Set (Polynomial ℚ))) = 2 ∧
      polynomial_quotient_basis p h_p ⟨0, by omega⟩ =
        Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial ℚ))) 1 ∧
      polynomial_quotient_basis p h_p ⟨1, by omega⟩ =
        Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial ℚ))) X := by
  have h_p : (X ^ 2 + 1 : Polynomial ℚ) ≠ 0 := by
    intro h0
    have h_deg : (X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
    rw [h0, natDegree_zero] at h_deg
    omega
  refine ⟨X ^ 2 + 1, h_p, by compute_degree!, ?_, ?_, ?_⟩
  · rw [finrank_polynomial_quotient _ h_p]
    compute_degree!
  · rw [polynomial_quotient_basis_apply]
    simp
  · rw [polynomial_quotient_basis_apply]
    simp

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.polynomial_quotient_linearIndependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_quotient_linearIndependent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.polynomial_quotient_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_quotient_span

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.polynomial_quotient_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_quotient_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.polynomial_quotient_basis_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_quotient_basis_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.finrank_polynomial_quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_polynomial_quotient

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.polynomial_quotient_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_quotient_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
