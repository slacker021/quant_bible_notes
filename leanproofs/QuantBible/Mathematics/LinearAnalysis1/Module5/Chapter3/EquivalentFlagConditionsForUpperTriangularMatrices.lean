/-
# Volume: Mathematics
# Chapter: Linear Analysis 1 / Module 5 / Chapter 3 - Upper-Triangular Matrices
# Target: Theorem: Equivalent Flag Conditions for Upper-Triangular Matrices
# Markdown Proof: [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 5.39 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The ordered basis is represented as `Basis (Fin n) F V`, and the leading flag subspace
  `span(v_1, ..., v_k)` is indexed by `k : Fin n` as `Submodule.span F (v '' {i : Fin n | i ≤ k})`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3

/--
Characterizes upper-triangularity of the matrix of a linear operator `T` with respect to an
ordered basis `b : Basis (Fin n) F V` via invariance of the leading flag subspaces
`span(b_0, ..., b_k)` and membership `T (b k) ∈ span(b_0, ..., b_k)`.
-/
theorem equivalent_flag_conditions_upper_triangular
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ}
    (T : V →ₗ[F] V)
    (b : Module.Basis (Fin n) F V) :
    ((∀ j k : Fin n, k < j → LinearMap.toMatrix b b T j k = 0) ↔
      (∀ k : Fin n, ∀ x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k}),
        T x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k}))) ∧
    ((∀ k : Fin n, ∀ x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k}),
        T x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k})) ↔
      (∀ k : Fin n, T (b k) ∈ Submodule.span F (b '' {i : Fin n | i ≤ k}))) := by
  have h_b_to_c :
      (∀ k : Fin n, ∀ x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k}),
          T x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k})) →
        (∀ k : Fin n, T (b k) ∈ Submodule.span F (b '' {i : Fin n | i ≤ k})) := by
    intro h_inv k
    exact h_inv k (b k) (Submodule.subset_span ⟨k, Set.mem_ofPred.mpr le_rfl, rfl⟩)
  have h_c_to_b :
      (∀ k : Fin n, T (b k) ∈ Submodule.span F (b '' {i : Fin n | i ≤ k})) →
        (∀ k : Fin n, ∀ x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k}),
          T x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k})) := by
    intro h_mem k x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      have h_sub : Submodule.span F (b '' {r : Fin n | r ≤ i}) ≤
          Submodule.span F (b '' {r : Fin n | r ≤ k}) :=
        Submodule.span_mono (Set.image_mono fun r hr => Set.mem_ofPred.mpr (le_trans hr hi))
      exact h_sub (h_mem i)
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    · intro a u _ hu
      rw [map_smul]
      exact Submodule.smul_mem _ a hu
  have h_c_to_a :
      (∀ k : Fin n, T (b k) ∈ Submodule.span F (b '' {i : Fin n | i ≤ k})) →
        (∀ j k : Fin n, k < j → LinearMap.toMatrix b b T j k = 0) := by
    intro h_mem j k hkj
    have h_coord_zero :
        ∀ x ∈ Submodule.span F (b '' {i : Fin n | i ≤ k}), b.repr x j = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, hi, rfl⟩
        have h_ne : i ≠ j := ne_of_lt (lt_of_le_of_lt hi hkj)
        rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne h_ne.symm]
      · simp
      · intro u v _ _ hu hv
        simp [map_add, hu, hv]
      · intro a u _ hu
        simp [map_smul, hu]
    rw [LinearMap.toMatrix_apply]
    exact h_coord_zero (T (b k)) (h_mem k)
  have h_a_to_c :
      (∀ j k : Fin n, k < j → LinearMap.toMatrix b b T j k = 0) →
        (∀ k : Fin n, T (b k) ∈ Submodule.span F (b '' {i : Fin n | i ≤ k})) := by
    intro h_ut k
    have h_exp : T (b k) = ∑ j : Fin n, LinearMap.toMatrix b b T j k • b j := by
      simpa [LinearMap.toMatrix_apply] using (b.sum_repr (T (b k))).symm
    rw [h_exp]
    refine Submodule.sum_mem _ ?_
    intro j _
    by_cases hjk : j ≤ k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjk, rfl⟩)
    · have hkj : k < j := lt_of_not_ge hjk
      rw [h_ut j k hkj, zero_smul]
      exact Submodule.zero_mem _
  exact ⟨⟨fun h => h_c_to_b (h_a_to_c h), fun h => h_c_to_a (h_b_to_c h)⟩,
         ⟨h_b_to_c, h_c_to_b⟩⟩

/--
Certifies that the hypotheses of `equivalent_flag_conditions_upper_triangular` are
jointly satisfiable on the nontrivial space `Fin 2 → ℝ` with a non-diagonal upper-triangular
operator.
-/
lemma equivalent_flag_conditions_upper_triangular_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      (∀ j k : Fin 2, k < j → LinearMap.toMatrix b b T j k = 0) ∧
      LinearMap.toMatrix b b T 0 1 ≠ 0 := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![0, 2]]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin b b M
  refine ⟨T, b, ?_, ?_⟩
  · intro j k hkj
    rw [show LinearMap.toMatrix b b T = M from LinearMap.toMatrix_toLin b b M]
    fin_cases j <;> fin_cases k <;> simp [M] at hkj ⊢
  · rw [show LinearMap.toMatrix b b T = M from LinearMap.toMatrix_toLin b b M]
    simp [M]

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.equivalent_flag_conditions_upper_triangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_flag_conditions_upper_triangular

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.equivalent_flag_conditions_upper_triangular_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_flag_conditions_upper_triangular_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3
