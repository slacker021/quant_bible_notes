import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 3
# Target: Theorem: Graded-Degree Basis Criterion for Polynomial Spaces
# Markdown Proof: [[Proof of Graded-Degree Basis Criterion for Polynomial Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 2 (Theorem 2.43 / Exercise 2.C), ISBN 978-3-031-41025-3
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ/ℂ to an arbitrary `[Field F]`.
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3

open Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a polynomial family indexed by `Fin (m + 1)` with exact degree
`deg (p k) = k` is linearly independent over any field `F`.
-/
private lemma graded_degree_linear_independent
    {F : Type*} [Field F]
    (m : ℕ)
    (p : Fin (m + 1) → Polynomial.degreeLT F (m + 1))
    (h_deg : ∀ k : Fin (m + 1), (p k : Polynomial F).degree = (k.val : WithBot ℕ)) :
    LinearIndependent F p := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h_sum
  by_contra h_not_zero
  push Not at h_not_zero
  -- Milestone 1: Form the nonempty finite set of nonzero-coefficient indices and take its maximum.
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => c k ≠ 0)
  have hS_nonempty : S.Nonempty := by
    rcases h_not_zero with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let d : Fin (m + 1) := S.max' hS_nonempty
  have hd_mem : d ∈ S := Finset.max'_mem S hS_nonempty
  have hcd_ne : c d ≠ 0 := (Finset.mem_filter.mp hd_mem).2
  have hc_gt_zero : ∀ k : Fin (m + 1), d < k → c k = 0 := by
    intro k hk
    by_contra hck
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
    exact not_lt_of_ge (Finset.le_max' S k hk_mem) hk
  -- Milestone 2: Coerce the linear dependence relation to `Polynomial F` and extract coeff `d`.
  have h_poly_sum : ∑ k : Fin (m + 1), c k • (p k : Polynomial F) = 0 := by
    have h_coe := congrArg Subtype.val h_sum
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h_coe
  have h_coeff : ∑ k : Fin (m + 1), c k * (p k : Polynomial F).coeff d.val = 0 := by
    have h_c := congrArg (fun q : Polynomial F => q.coeff d.val) h_poly_sum
    simpa [Polynomial.coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using h_c
  -- Milestone 3: Every term with `k ≠ d` vanishes (either `c k = 0` or `deg (p k) < d`).
  have h_term_zero : ∀ k : Fin (m + 1), k ≠ d → c k * (p k : Polynomial F).coeff d.val = 0 := by
    intro k hk_ne
    rcases lt_or_gt_of_ne hk_ne with h_lt | h_gt
    · have h_deg_lt : (p k : Polynomial F).degree < (d.val : WithBot ℕ) := by
        rw [h_deg k]
        exact WithBot.coe_lt_coe.mpr h_lt
      have h_coeff_zero : (p k : Polynomial F).coeff d.val = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt h_deg_lt
      rw [h_coeff_zero, mul_zero]
    · rw [hc_gt_zero k h_gt, zero_mul]
  have h_single : c d * (p d : Polynomial F).coeff d.val = 0 := by
    rw [Finset.sum_eq_single d] at h_coeff
    · exact h_coeff
    · intro k _ hk_ne
      exact h_term_zero k hk_ne
    · intro hd_abs
      exact absurd (Finset.mem_univ d) hd_abs
  -- Milestone 4: The leading coefficient of `p d` is nonzero, contradicting `c d ≠ 0`.
  have h_pd_ne : (p d : Polynomial F) ≠ 0 := by
    intro h0
    have := h_deg d
    rw [h0, Polynomial.degree_zero] at this
    exact WithBot.bot_ne_coe this
  have h_pd_natDeg : (p d : Polynomial F).natDegree = d.val :=
    Polynomial.natDegree_eq_of_degree_eq_some (h_deg d)
  have h_lc_ne : (p d : Polynomial F).coeff d.val ≠ 0 := by
    rw [← h_pd_natDeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr h_pd_ne
  exact h_lc_ne ((mul_eq_zero.mp h_single).resolve_left hcd_ne)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the graded-degree basis criterion for the polynomial space
`Polynomial.degreeLT F (m + 1)`: any family of `m + 1` polynomials with exact
degrees `0, 1, ..., m` is linearly independent and spans the entire space.
-/
theorem graded_degree_basis_criterion
    {F : Type*} [Field F]
    (m : ℕ)
    (p : Fin (m + 1) → Polynomial.degreeLT F (m + 1))
    (h_deg : ∀ k : Fin (m + 1), (p k : Polynomial F).degree = (k.val : WithBot ℕ)) :
    LinearIndependent F p ∧ Submodule.span F (Set.range p) = ⊤ := by
  -- Milestone 1: Establish linear independence via the highest-degree coefficient argument.
  have h_li : LinearIndependent F p :=
    graded_degree_linear_independent m p h_deg
  -- Milestone 2: Conclude full span from `card = finrank (degreeLT F (m + 1)) = m + 1`.
  have h_card : Fintype.card (Fin (m + 1)) = Module.finrank F (Polynomial.degreeLT F (m + 1)) := by
    rw [Fintype.card_fin, (Polynomial.degreeLTEquiv F (m + 1)).finrank_eq,
      Module.finrank_fin_fun]
  have h_span : Submodule.span F (Set.range p) = ⊤ :=
    h_li.span_eq_top_of_card_eq_finrank h_card
  exact ⟨h_li, h_span⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `graded_degree_basis_criterion` are jointly
satisfiable over `ℝ` for `m = 2` with the non-degenerate family
`p₀(z) = 1`, `p₁(z) = z + 1`, and `p₂(z) = z^2 + z + 1`.
-/
lemma graded_degree_basis_criterion_witness :
    ∃ (p : Fin 3 → Polynomial.degreeLT ℝ 3),
      (∀ k : Fin 3, (p k : Polynomial ℝ).degree = (k.val : WithBot ℕ)) ∧
      (Set.range p).Nonempty ∧
      p 0 ≠ p 1 := by
  let q0 : Polynomial ℝ := 1
  let q1 : Polynomial ℝ := X + 1
  let q2 : Polynomial ℝ := X ^ 2 + X + 1
  have hq0_deg : q0.degree = (0 : WithBot ℕ) := by
    change (1 : Polynomial ℝ).degree = 0
    exact Polynomial.degree_one
  have hq1_deg : q1.degree = (1 : WithBot ℕ) := by
    have h_lt : (1 : Polynomial ℝ).degree < (X : Polynomial ℝ).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    rw [Polynomial.degree_add_eq_left_of_degree_lt h_lt, Polynomial.degree_X]
  have hq2_deg : q2.degree = (2 : WithBot ℕ) := by
    have h_lt1 : (1 : Polynomial ℝ).degree < (X : Polynomial ℝ).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    have h_lt2 : (X + 1 : Polynomial ℝ).degree < (X ^ 2 : Polynomial ℝ).degree := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt h_lt1, Polynomial.degree_X,
          Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    have h_eq : q2 = X ^ 2 + (X + 1) := by ring
    rw [h_eq, Polynomial.degree_add_eq_left_of_degree_lt h_lt2, Polynomial.degree_X_pow]
    rfl
  let p : Fin 3 → Polynomial.degreeLT ℝ 3 := fun k =>
    match k with
    | ⟨0, _⟩ =>
      ⟨q0, Polynomial.mem_degreeLT.mpr <| by
        rw [hq0_deg]; exact WithBot.coe_lt_coe.mpr (by norm_num)⟩
    | ⟨1, _⟩ =>
      ⟨q1, Polynomial.mem_degreeLT.mpr <| by
        rw [hq1_deg]; exact WithBot.coe_lt_coe.mpr (by norm_num)⟩
    | ⟨2, _⟩ =>
      ⟨q2, Polynomial.mem_degreeLT.mpr <| by
        rw [hq2_deg]; exact WithBot.coe_lt_coe.mpr (by norm_num)⟩
  refine ⟨p, ?_, ⟨p 0, ⟨0, rfl⟩⟩, ?_⟩
  · intro k
    fin_cases k
    · exact hq0_deg
    · exact hq1_deg
    · exact hq2_deg
  · intro h_eq
    have h_deg_eq : (p 0 : Polynomial ℝ).degree = (p 1 : Polynomial ℝ).degree :=
      congrArg (fun x : Polynomial.degreeLT ℝ 3 => (x : Polynomial ℝ).degree) h_eq
    rw [hq0_deg, hq1_deg] at h_deg_eq
    norm_num at h_deg_eq

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.graded_degree_basis_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graded_degree_basis_criterion

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.graded_degree_basis_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graded_degree_basis_criterion_witness

end QuantBible.LinearAnalysis1.Module2.Chapter3
