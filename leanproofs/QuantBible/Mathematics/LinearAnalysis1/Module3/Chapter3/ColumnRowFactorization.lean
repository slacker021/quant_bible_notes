module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 3 - Matrices
# Target: Theorem: Column-Row Factorization
# Markdown Proof: [[Proof of Column-Row Factorization]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3, Section 3C, 3.55 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is parameterized by `[Field 𝔽]`, covering both `ℝ` and `ℂ`.
  The column space is defined as the span of the columns of `A` in `Fin m → 𝔽`.
  Boundary cases `m = 0`, `n = 0`, and `c = 0` are handled uniformly by `Fin`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

public section

namespace QuantBible.LinearAnalysis1.Module3.Chapter3

-- Shared ambient scalar field
variable {𝔽 : Type*} [Field 𝔽]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the column-row factorization theorem: for any `m`-by-`n` matrix `A` over a field
`𝔽` whose column space `U = Submodule.span 𝔽 (Set.range (fun k j => A j k))` has dimension `c`,
there exist an `m`-by-`c` matrix `C` and a `c`-by-`n` matrix `R` such that `A = C * R`.
-/
theorem column_row_factorization
    (m n c : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (hc :
      Module.finrank 𝔽
        (Submodule.span 𝔽 (Set.range (fun k : Fin n => fun j : Fin m => A j k))) = c) :
    ∃ (C : Matrix (Fin m) (Fin c) 𝔽) (R : Matrix (Fin c) (Fin n) 𝔽), A = C * R := by
  let cols : Fin n → (Fin m → 𝔽) := fun k j => A j k
  let U : Submodule 𝔽 (Fin m → 𝔽) := Submodule.span 𝔽 (Set.range cols)
  -- Milestone 1: Obtain a basis of the column space `U` indexed by `Fin c`.
  let bU : Module.Basis (Fin (Module.finrank 𝔽 U)) 𝔽 U := Module.finBasis 𝔽 U
  let b : Module.Basis (Fin c) 𝔽 U := bU.reindex (finCongr hc)
  -- Milestone 2: Construct `C` whose `r`-th column is the `r`-th basis vector of `U`.
  let C : Matrix (Fin m) (Fin c) 𝔽 := Matrix.of fun j r => (b r : Fin m → 𝔽) j
  -- Milestone 3: Construct `R` whose `k`-th column gives the coordinates of `cols k` in `b`.
  let colMem : ∀ k : Fin n, cols k ∈ U := fun k =>
    Submodule.subset_span (Set.mem_range_self k)
  let R : Matrix (Fin c) (Fin n) 𝔽 := Matrix.of fun r k => b.repr ⟨cols k, colMem k⟩ r
  refine ⟨C, R, ?_⟩
  -- Milestone 4: Verify `A = C * R` entrywise using the basis representation identity.
  ext j k
  have h_repr : ∑ r : Fin c, (b.repr ⟨cols k, colMem k⟩ r) • (b r : Fin m → 𝔽) = cols k := by
    have h_sum := b.sum_repr ⟨cols k, colMem k⟩
    have h_val : (↑(∑ r : Fin c, b.repr ⟨cols k, colMem k⟩ r • b r) : Fin m → 𝔽) = cols k :=
      congrArg Subtype.val h_sum
    rw [Submodule.coe_sum] at h_val
    exact h_val
  have h_eval : ∑ r : Fin c, b.repr ⟨cols k, colMem k⟩ r * (b r : Fin m → 𝔽) j = A j k := by
    have h_at_j := congrFun h_repr j
    simpa [cols, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h_at_j
  calc
    A j k = ∑ r : Fin c, b.repr ⟨cols k, colMem k⟩ r * (b r : Fin m → 𝔽) j := h_eval.symm
    _ = ∑ r : Fin c, (b r : Fin m → 𝔽) j * b.repr ⟨cols k, colMem k⟩ r := by
          refine Finset.sum_congr rfl ?_
          intro r _
          exact mul_comm _ _
    _ = (C * R) j k := by
          simp [C, R, Matrix.mul_apply]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `column_row_factorization` are jointly satisfiable
by the explicit `2`-by-`3` matrix `[[1, 0, 1], [0, 1, 1]]` over `ℝ` of column rank `2`,
mirroring the witness in the Markdown proof.
-/
lemma column_row_factorization_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ),
      A ≠ 0 ∧
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun k : Fin 3 => fun j : Fin 2 => A j k))) = 2 ∧
      ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 3) ℝ), A = C * R := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun j k =>
      match j, k with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => 1
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => 1
  have h_ne : A ≠ 0 := by
    intro hA
    have h00 : A 0 0 = (0 : ℝ) := congrFun (congrFun hA 0) 0
    simp [A] at h00
  have h_span_top :
      Submodule.span ℝ (Set.range (fun k : Fin 3 => fun j : Fin 2 => A j k)) = ⊤ := by
    apply top_unique
    intro v _
    have h0 : (fun j : Fin 2 => A j 0) ∈
        Submodule.span ℝ (Set.range (fun k : Fin 3 => fun j : Fin 2 => A j k)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : (fun j : Fin 2 => A j 1) ∈
        Submodule.span ℝ (Set.range (fun k : Fin 3 => fun j : Fin 2 => A j k)) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h_eq : v = v 0 • (fun j : Fin 2 => A j 0) + v 1 • (fun j : Fin 2 => A j 1) := by
      ext j
      fin_cases j <;> simp [A]
    rw [h_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  have h_rank :
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun k : Fin 3 => fun j : Fin 2 => A j k))) = 2 := by
    rw [h_span_top, finrank_top, Module.finrank_fin_fun]
  exact ⟨A, h_ne, h_rank, column_row_factorization 2 3 2 A h_rank⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.column_row_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms column_row_factorization

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.column_row_factorization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms column_row_factorization_witness

end QuantBible.LinearAnalysis1.Module3.Chapter3
