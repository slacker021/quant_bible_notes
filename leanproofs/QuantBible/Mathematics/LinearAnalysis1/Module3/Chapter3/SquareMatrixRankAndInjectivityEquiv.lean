-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 3 - Matrices
# Target: Theorem: Square-Matrix Rank and Injectivity Equivalences
# Markdown Proof: [[Proof of Square-Matrix Rank and Injectivity Equivalences]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3C / 3D
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` or `ℂ` to any `[Field 𝔽]`.
  Columns and rows of `A` are represented as vectors in `Fin n → 𝔽` (canonically
  isomorphic to `Matrix (Fin n) (Fin 1) 𝔽` and `Matrix (Fin 1) (Fin n) 𝔽`).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- Canonical Mathlib types `Matrix`, `LinearMap.toMatrix`, `Module.Basis`,
-- `LinearIndependent`, and `Submodule.span` are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expresses the image of a basis linear combination under `T` in terms of the
columns of `A = LinearMap.toMatrix u v T` and the codomain basis `v`.
-/
private lemma map_sum_eq_sum_col
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {n : ℕ}
    (u v : Module.Basis (Fin n) 𝔽 V)
    (T : V →ₗ[𝔽] V)
    (a : Fin n → 𝔽) :
    T (∑ k : Fin n, a k • u k) =
      ∑ j : Fin n, (∑ k : Fin n, a k * (LinearMap.toMatrix u v T) j k) • v j := by
  have h_lin : T (∑ k : Fin n, a k • u k) = ∑ k : Fin n, a k • T (u k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
  rw [h_lin]
  calc
    ∑ k : Fin n, a k • T (u k)
      = ∑ k : Fin n, a k • (∑ j : Fin n, (LinearMap.toMatrix u v T) j k • v j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        simp [LinearMap.toMatrix_apply]
    _ = ∑ k : Fin n, ∑ j : Fin n, (a k * (LinearMap.toMatrix u v T) j k) • v j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
    _ = ∑ j : Fin n, ∑ k : Fin n, (a k * (LinearMap.toMatrix u v T) j k) • v j :=
        Finset.sum_comm
    _ = ∑ j : Fin n, (∑ k : Fin n, a k * (LinearMap.toMatrix u v T) j k) • v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul]

/--
Identifies the span of the columns of `A` with the range of `A.mulVecLin`.
-/
private lemma span_cols_eq_range_mulVecLin
    {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝔽) :
    Submodule.span 𝔽 (Set.range (fun k : Fin n => fun j : Fin n => A j k)) =
      LinearMap.range A.mulVecLin := by
  ext y
  constructor
  · intro hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k 1, ?_⟩
      ext j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · exact ⟨0, by simp⟩
    · rintro x z _ _ ⟨vx, rfl⟩ ⟨vz, rfl⟩
      exact ⟨vx + vz, by simp [Matrix.mulVec_add]⟩
    · rintro c x _ ⟨vx, rfl⟩
      exact ⟨c • vx, by simp⟩
  · rintro ⟨x, rfl⟩
    have h_eq : A.mulVecLin x = ∑ k : Fin n, x k • (fun j : Fin n => A j k) := by
      ext j
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [h_eq]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/--
Identifies the span of the rows of `A` with the range of `A.transpose.mulVecLin`.
-/
private lemma span_rows_eq_range_transpose_mulVecLin
    {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝔽) :
    Submodule.span 𝔽 (Set.range (fun j : Fin n => A j)) =
      LinearMap.range A.transpose.mulVecLin := by
  simpa [Matrix.transpose_apply] using span_cols_eq_range_mulVecLin A.transpose

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
For a linear operator `T` on an `n`-dimensional vector space `V` (`n ≥ 1`) with
bases `u` and `v` and matrix `A = LinearMap.toMatrix u v T`, establishes the
equivalence of injectivity of `T`, linear independence of the columns of `A`,
spanning of `𝔽^n` by the columns of `A`, spanning of `𝔽^n` by the rows of `A`,
and linear independence of the rows of `A`.
-/
theorem square_matrix_rank_and_injectivity_equiv
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ}
    (hn : 0 < n)
    (u v : Module.Basis (Fin n) 𝔽 V)
    (T : V →ₗ[𝔽] V) :
    let A : Matrix (Fin n) (Fin n) 𝔽 := LinearMap.toMatrix u v T
    let cols : Fin n → (Fin n → 𝔽) := fun k j => A j k
    let rows : Fin n → (Fin n → 𝔽) := fun j => A j
    (Function.Injective T ↔ LinearIndependent 𝔽 cols) ∧
    (LinearIndependent 𝔽 cols ↔ Submodule.span 𝔽 (Set.range cols) = ⊤) ∧
    (Submodule.span 𝔽 (Set.range cols) = ⊤ ↔ Submodule.span 𝔽 (Set.range rows) = ⊤) ∧
    (Submodule.span 𝔽 (Set.range rows) = ⊤ ↔ LinearIndependent 𝔽 rows) := by
  have _ : 0 < n := hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro A cols rows
  have h_card : Fintype.card (Fin n) = Module.finrank 𝔽 (Fin n → 𝔽) := by
    simp
  -- Coordinate equivalence: T (∑ k, a k • u k) = 0 ↔ ∑ k, a k • cols k = 0.
  have h_coord : ∀ a : Fin n → 𝔽,
      T (∑ k : Fin n, a k • u k) = 0 ↔ ∑ k : Fin n, a k • cols k = 0 := by
    intro a
    rw [map_sum_eq_sum_col u v T a]
    constructor
    · intro h_zero
      ext j
      have h_lin : ∀ j : Fin n, ∑ k : Fin n, a k * A j k = 0 := by
        intro j
        have h_eq := Fintype.linearIndependent_iff.mp v.linearIndependent
          (fun j => ∑ k : Fin n, a k * A j k) h_zero j
        exact h_eq
      simpa [cols, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h_lin j
    · intro h_col
      have h_entry : ∀ j : Fin n, ∑ k : Fin n, a k * A j k = 0 := by
        intro j
        have hj := congr_fun h_col j
        simpa [cols, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h_entry j, zero_smul]
  -- Equivalence (b) ↔ (c): columns linearly independent ↔ columns span 𝔽^n.
  have h_bc : LinearIndependent 𝔽 cols ↔ Submodule.span 𝔽 (Set.range cols) = ⊤ := by
    constructor
    · intro h_li
      exact h_li.span_eq_top_of_card_eq_finrank h_card
    · intro h_span
      exact linearIndependent_of_top_le_span_of_card_eq_finrank h_span.ge h_card
  -- Equivalence (d) ↔ (e): rows span 𝔽^n ↔ rows linearly independent.
  have h_de : Submodule.span 𝔽 (Set.range rows) = ⊤ ↔ LinearIndependent 𝔽 rows := by
    constructor
    · intro h_span
      exact linearIndependent_of_top_le_span_of_card_eq_finrank h_span.ge h_card
    · intro h_li
      exact h_li.span_eq_top_of_card_eq_finrank h_card
  -- Equivalence (a) ↔ (b): T injective ↔ columns linearly independent.
  have h_ab : Function.Injective T ↔ LinearIndependent 𝔽 cols := by
    constructor
    · intro h_inj
      refine Fintype.linearIndependent_iff.mpr fun a ha => ?_
      have h_tzero : T (∑ k : Fin n, a k • u k) = 0 := (h_coord a).mpr ha
      have h_sum_zero : ∑ k : Fin n, a k • u k = 0 := h_inj (by rwa [map_zero])
      exact Fintype.linearIndependent_iff.mp u.linearIndependent a h_sum_zero
    · intro h_li
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h_repr : x = ∑ k : Fin n, u.repr x k • u k := (u.sum_repr x).symm
      rw [h_repr] at hx
      have h_col_zero : ∑ k : Fin n, u.repr x k • cols k = 0 := (h_coord (u.repr x)).mp hx
      have h_coeff_zero : ∀ k : Fin n, u.repr x k = 0 :=
        Fintype.linearIndependent_iff.mp h_li (u.repr x) h_col_zero
      rw [h_repr]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h_coeff_zero k, zero_smul]
  -- Equivalence (c) ↔ (d): column span = ⊤ ↔ row span = ⊤ via equality of column and row rank.
  have h_cd : Submodule.span 𝔽 (Set.range cols) = ⊤ ↔ Submodule.span 𝔽 (Set.range rows) = ⊤ := by
    have h_col_rank : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range cols)) = A.transpose.rank := by
      exact Matrix.finrank_span_range_row A.transpose
    have h_row_rank : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range rows)) = A.rank := by
      exact Matrix.finrank_span_range_row A
    have h_rank_eq :
        Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range cols)) =
          Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range rows)) := by
      rw [h_col_rank, h_row_rank, A.rank_transpose]
    constructor
    · intro h_top
      refine Submodule.eq_top_of_finrank_eq ?_
      calc
        Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range rows))
          = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range cols)) := h_rank_eq.symm
        _ = Module.finrank 𝔽 (⊤ : Submodule 𝔽 (Fin n → 𝔽)) := by rw [h_top]
        _ = Module.finrank 𝔽 (Fin n → 𝔽) := finrank_top 𝔽 (Fin n → 𝔽)
    · intro h_top
      refine Submodule.eq_top_of_finrank_eq ?_
      calc
        Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range cols))
          = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range rows)) := h_rank_eq
        _ = Module.finrank 𝔽 (⊤ : Submodule 𝔽 (Fin n → 𝔽)) := by rw [h_top]
        _ = Module.finrank 𝔽 (Fin n → 𝔽) := finrank_top 𝔽 (Fin n → 𝔽)
  exact ⟨h_ab, h_bc, h_cd, h_de⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `square_matrix_rank_and_injectivity_equiv`
are jointly satisfiable by the non-trivial shear operator
`T(x₁, x₂) = (x₁ + x₂, x₂)` on `Fin 2 → ℝ` with standard bases, which is
injective and non-identity.
-/
lemma square_matrix_rank_and_injectivity_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      (0 < 2) ∧ Function.Injective T ∧ T ≠ LinearMap.id := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0 + x 1, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp; ring
        · simp }
  refine ⟨T, by norm_num, ?_, ?_⟩
  · intro x y hxy
    have h1 : x 1 = y 1 := by
      have := congr_fun hxy 1
      simpa [T] using this
    have h0 : x 0 + x 1 = y 0 + y 1 := by
      have := congr_fun hxy 0
      simpa [T] using this
    ext i
    fin_cases i
    · change x 0 = y 0
      linarith
    · exact h1
  · intro h_id
    have h_val := congr_fun (LinearMap.congr_fun h_id ![0, 1]) 0
    simp [T] at h_val

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.square_matrix_rank_and_injectivity_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms square_matrix_rank_and_injectivity_equiv

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.square_matrix_rank_and_injectivity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms square_matrix_rank_and_injectivity_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
