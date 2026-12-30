-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 4
# Target: Theorem: Similarity Invariance of the Matrix Trace and Basis Independence
# Markdown Proof: [[Proof of Similarity Invariance of the Matrix Trace]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 10
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from ℝ/ℂ to any field `𝔽` for coordinate-free Mathlib alignment.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that similar square matrices over a field have equal trace.
-/
theorem matrix_trace_similarity_invariance
    {𝔽 : Type*}
    [Field 𝔽]
    {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝔽)
    (P : (Matrix (Fin n) (Fin n) 𝔽)ˣ)
    (h_sim : B = (↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽) * A * (↑P : Matrix (Fin n) (Fin n) 𝔽)) :
    Matrix.trace B = Matrix.trace A := by
  by_cases hn : n = 0
  · subst hn
    -- For n = 0, both matrices are empty and the trace is an empty sum equal to 0.
    simp [Matrix.trace]
  · -- For n ≥ 1, apply associativity, cyclic commutativity, and the inverse law.
    have h_assoc :
        (↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽) * A * (↑P : Matrix (Fin n) (Fin n) 𝔽) =
          (↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽) * (A * (↑P : Matrix (Fin n) (Fin n) 𝔽)) := by
      exact Matrix.mul_assoc _ _ _
    have h_inv :
        (↑P : Matrix (Fin n) (Fin n) 𝔽) * (↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽) = 1 :=
      Units.mul_inv P
    calc
      Matrix.trace B
          = Matrix.trace
              ((↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽) * A * (↑P : Matrix (Fin n) (Fin n) 𝔽)) := by
            rw [h_sim]
      _ = Matrix.trace
            ((↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽) * (A * (↑P : Matrix (Fin n) (Fin n) 𝔽))) := by
            rw [h_assoc]
      _ = Matrix.trace
            ((A * (↑P : Matrix (Fin n) (Fin n) 𝔽)) * (↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽)) := by
            exact Matrix.trace_mul_comm _ _
      _ = Matrix.trace
            (A * ((↑P : Matrix (Fin n) (Fin n) 𝔽) * (↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽))) := by
            rw [Matrix.mul_assoc]
      _ = Matrix.trace (A * 1) := by
            rw [h_inv]
      _ = Matrix.trace A := by
            rw [Matrix.mul_one]

/--
Establishes that the coordinate trace of a linear operator on a finite-dimensional
vector space is independent of the choice of ordered basis.
-/
theorem operator_trace_basis_independence
    {𝔽 : Type*}
    [Field 𝔽]
    {V : Type*}
    [AddCommGroup V]
    [Module 𝔽 V]
    {d : ℕ}
    (T : V →ₗ[𝔽] V)
    (b b' : Module.Basis (Fin d) 𝔽 V) :
    Matrix.trace (LinearMap.toMatrix b' b' T) = Matrix.trace (LinearMap.toMatrix b b T) := by
  let M : Matrix (Fin d) (Fin d) 𝔽 := LinearMap.toMatrix b b T
  let M' : Matrix (Fin d) (Fin d) 𝔽 := LinearMap.toMatrix b' b' T
  let C_mat : Matrix (Fin d) (Fin d) 𝔽 := LinearMap.toMatrix b' b LinearMap.id
  let C_inv_mat : Matrix (Fin d) (Fin d) 𝔽 := LinearMap.toMatrix b b' LinearMap.id
  have h_mul_inv : C_mat * C_inv_mat = 1 := by
    calc
      C_mat * C_inv_mat
          = LinearMap.toMatrix b b (LinearMap.id.comp LinearMap.id) := by
            symm
            exact LinearMap.toMatrix_comp b b' b LinearMap.id LinearMap.id
      _ = LinearMap.toMatrix b b LinearMap.id := by rfl
      _ = 1 := by exact LinearMap.toMatrix_id b
  have h_inv_mul : C_inv_mat * C_mat = 1 := by
    calc
      C_inv_mat * C_mat
          = LinearMap.toMatrix b' b' (LinearMap.id.comp LinearMap.id) := by
            symm
            exact LinearMap.toMatrix_comp b' b b' LinearMap.id LinearMap.id
      _ = LinearMap.toMatrix b' b' LinearMap.id := by rfl
      _ = 1 := by exact LinearMap.toMatrix_id b'
  let C : (Matrix (Fin d) (Fin d) 𝔽)ˣ :=
    ⟨C_mat, C_inv_mat, h_mul_inv, h_inv_mul⟩
  have h_sim :
      M' = (↑C⁻¹ : Matrix (Fin d) (Fin d) 𝔽) * M * (↑C : Matrix (Fin d) (Fin d) 𝔽) := by
    calc
      M' = LinearMap.toMatrix b' b' (LinearMap.id.comp (T.comp LinearMap.id)) := by
            simp [M']
      _ = LinearMap.toMatrix b b' LinearMap.id *
            LinearMap.toMatrix b' b (T.comp LinearMap.id) := by
            exact LinearMap.toMatrix_comp b' b b' LinearMap.id (T.comp LinearMap.id)
      _ = LinearMap.toMatrix b b' LinearMap.id *
            (LinearMap.toMatrix b b T * LinearMap.toMatrix b' b LinearMap.id) := by
            rw [LinearMap.toMatrix_comp b' b b T LinearMap.id]
      _ = (↑C⁻¹ : Matrix (Fin d) (Fin d) 𝔽) * M * (↑C : Matrix (Fin d) (Fin d) 𝔽) := by
            rw [← Matrix.mul_assoc]
            rfl
  exact matrix_trace_similarity_invariance M M' C h_sim

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `matrix_trace_similarity_invariance` are jointly
satisfiable over `ℂ` with `n = 2` using two distinct similar matrices whose
diagonal entries differ while their traces coincide.
-/
lemma matrix_trace_similarity_invariance_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ),
      B = (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * A * (↑P : Matrix (Fin 2) (Fin 2) ℂ) ∧
      Matrix.trace B = Matrix.trace A ∧
      A ≠ B := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, 4]
  let P_mat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
  let P_inv_mat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 1]
  have h_mul_inv : P_mat * P_inv_mat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P_mat, P_inv_mat, Matrix.mul_apply]
  have h_inv_mul : P_inv_mat * P_mat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P_mat, P_inv_mat, Matrix.mul_apply]
  let P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨P_mat, P_inv_mat, h_mul_inv, h_inv_mul⟩
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![3, 2; 1, 2]
  have h_sim : B = (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * A * (↑P : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, P, P_mat, P_inv_mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have h_trace : Matrix.trace B = Matrix.trace A :=
    matrix_trace_similarity_invariance A B P h_sim
  have h_ne : A ≠ B := by
    intro h_eq
    have h00 : A 0 0 = B 0 0 := congr_fun (congr_fun h_eq 0) 0
    simp [A, B] at h00
  exact ⟨A, B, P, h_sim, h_trace, h_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.matrix_trace_similarity_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_trace_similarity_invariance

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_basis_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_basis_independence

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.matrix_trace_similarity_invariance_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_trace_similarity_invariance_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4
