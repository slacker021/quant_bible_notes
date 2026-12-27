-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 3 - Matrices
# Target: Proposition: Outer-Product Characterization of Rank-One Matrices
# Markdown Proof: [[Proof of Outer-Product Characterization of Rank-One Matrices]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3,
  Section 3C (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to any `[Field F]`, and matrices are
  represented with 0-indexed `Fin m` and `Fin n` index sets corresponding to `{1, ..., m}`
  and `{1, ..., n}`. The hypothesis `m, n ≥ 1` is implied by `A ≠ 0` and therefore need not
  be assumed separately.
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3

open Matrix

-- Zone 5: Primary Target Theorem
/--
Establishes that a nonzero `m × n` matrix `A` over a field `F` has rank `1` if and only if
there exist nonzero vectors `c : Fin m → F` and `d : Fin n → F` such that
`A j k = c j * d k` for all `j : Fin m` and `k : Fin n`.
-/
theorem rank_eq_one_iff_outer_product
    {F : Type*} [Field F]
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F)
    (hA : A ≠ 0) :
    A.rank = 1 ↔
      ∃ (c : Fin m → F) (d : Fin n → F),
        c ≠ 0 ∧ d ≠ 0 ∧ ∀ (j : Fin m) (k : Fin n), A j k = c j * d k := by
  constructor
  · -- Forward direction: `rank A = 1` implies outer-product factorization.
    intro h_rank
    unfold Matrix.rank Matrix.cRank at h_rank
    change Module.finrank F (Submodule.span F (Set.range A.col)) = 1 at h_rank
    rw [finrank_eq_one_iff'] at h_rank
    rcases h_rank with ⟨v, hv_ne, hv_span⟩
    let c : Fin m → F := v.val
    have hc_ne : c ≠ 0 := by
      intro hc
      apply hv_ne
      exact Subtype.ext hc
    -- Each column of `A` lies in the column space, hence is a scalar multiple of `c`.
    have h_col : ∀ k : Fin n, ∃ a : F, ∀ j : Fin m, A j k = c j * a := by
      intro k
      let col_k : Submodule.span F (Set.range A.col) :=
        ⟨A.col k, Submodule.subset_span ⟨k, rfl⟩⟩
      rcases hv_span col_k with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      intro j
      have hj := congrArg (fun (x : Submodule.span F (Set.range A.col)) => x.val j) ha
      calc
        A j k = A.col k j := rfl
        _ = (a • c) j := hj.symm
        _ = c j * a := by simp [mul_comm]
    choose d hd using h_col
    -- Because `A ≠ 0`, some entry `A j₀ k₀` is nonzero, forcing `d ≠ 0`.
    have hd_ne : d ≠ 0 := by
      intro hd0
      apply hA
      ext j k
      rw [hd k j, hd0]
      simp
    exact ⟨c, d, hc_ne, hd_ne, fun j k => hd k j⟩
  · -- Reverse direction: outer-product factorization of a nonzero matrix implies `rank A = 1`.
    rintro ⟨c, d, hc_ne, hd_ne, h_eq⟩
    have h_span_eq : Submodule.span F (Set.range A.col) = Submodule.span F {c} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have h_col_eq : A.col k = d k • c := by
          ext j
          change A j k = d k * c j
          rw [h_eq j k, mul_comm]
        rw [h_col_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
      · rw [Submodule.span_singleton_le_iff_mem]
        have h_exists_d : ∃ k₀ : Fin n, d k₀ ≠ 0 := by
          by_contra h_all
          push Not at h_all
          exact hd_ne (funext h_all)
        rcases h_exists_d with ⟨k₀, hk₀⟩
        have hc_eq : c = (d k₀)⁻¹ • A.col k₀ := by
          ext j
          change c j = (d k₀)⁻¹ * A j k₀
          rw [h_eq j k₀]
          field_simp [hk₀]
        rw [hc_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k₀, rfl⟩)
    unfold Matrix.rank Matrix.cRank
    change Module.finrank F (Submodule.span F (Set.range A.col)) = 1
    rw [h_span_eq, finrank_span_singleton hc_ne]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `rank_eq_one_iff_outer_product` are jointly satisfiable
by the explicit `2 × 3` matrix `[[1, 2, 0], [1, 2, 0]]` over `ℚ`, with `c = (1, 1)` and
`d = (1, 2, 0)`.
-/
lemma rank_eq_one_iff_outer_product_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℚ)
      (c : Fin 2 → ℚ)
      (d : Fin 3 → ℚ),
      A ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      (∀ (j : Fin 2) (k : Fin 3), A j k = c j * d k) ∧
      A.rank = 1 := by
  let A : Matrix (Fin 2) (Fin 3) ℚ := ![![1, 2, 0], ![1, 2, 0]]
  let c : Fin 2 → ℚ := ![1, 1]
  let d : Fin 3 → ℚ := ![1, 2, 0]
  have hA : A ≠ 0 := by
    intro h
    have h00 : A 0 0 = 0 := by rw [h]; rfl
    norm_num [A] at h00
  have hc : c ≠ 0 := by
    intro h
    have h0 : c 0 = 0 := by rw [h]; rfl
    norm_num [c] at h0
  have hd : d ≠ 0 := by
    intro h
    have h0 : d 0 = 0 := by rw [h]; rfl
    norm_num [d] at h0
  have h_eq : ∀ (j : Fin 2) (k : Fin 3), A j k = c j * d k := by
    intro j k
    fin_cases j <;> fin_cases k <;> norm_num [A, c, d]
  have h_rank : A.rank = 1 :=
    (rank_eq_one_iff_outer_product A hA).mpr ⟨c, d, hc, hd, h_eq⟩
  exact ⟨A, c, d, hA, hc, hd, h_eq, h_rank⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.rank_eq_one_iff_outer_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_eq_one_iff_outer_product

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.rank_eq_one_iff_outer_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_eq_one_iff_outer_product_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
