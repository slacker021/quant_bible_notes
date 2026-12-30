/-
# Volume: Mathematics
# Chapter: Linear Analysis 1 / Module 5 / Chapter 3 - Upper-Triangular Matrices
# Target: Proposition: Annihilating Polynomial of an Upper-Triangular Operator
# Markdown Proof: [[Proof of Annihilating Polynomial of an Upper-Triangular Operator]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 5.41 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The product `(T - λ_1 I) ⋯ (T - λ_n I)` is formalized as `((List.finRange n).map fun i => T - (LinearMap.toMatrix b b T i i) • LinearMap.id).prod`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3

/--
Proves that for an upper-triangular matrix representation of `T` in a basis `b`,
applying `(T - λ_0 I) ⋯ (T - λ_{k-1} I)` annihilates every basis vector `b j` with `j < k`.
-/
private lemma prod_annihilates_prefix
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ}
    (T : V →ₗ[F] V)
    (b : Module.Basis (Fin n) F V)
    (h_ut : ∀ j k : Fin n, k < j → LinearMap.toMatrix b b T j k = 0) :
    ∀ k : ℕ, ∀ hk : k ≤ n,
      ∀ x ∈ Submodule.span F (b '' {i : Fin n | i.val < k}),
        (((List.finRange n).take k).map
          (fun i => T - (LinearMap.toMatrix b b T i i) • LinearMap.id)).prod x = 0 := by
  intro k
  induction k with
  | zero =>
    intro _ x hx
    have h_empty : {i : Fin n | i.val < 0} = ∅ := by
      ext i
      simp
    rw [h_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hx
    simp [hx]
  | succ k ih =>
    intro hk x hx
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    let kf : Fin n := ⟨k, hk_lt⟩
    have h_take : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [kf] := by
      have h_get : (List.finRange n)[k]? = some kf := by
        simp [kf, hk_lt]
      simpa [List.take_succ_eq_append_getElem hk_lt] using rfl
    rw [h_take, List.map_append, List.prod_append]
    simp only [List.map_singleton, List.prod_singleton, Module.End.mul_apply]
    apply ih (Nat.le_of_succ_le hk)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      have h_exp : T (b i) = ∑ j : Fin n, LinearMap.toMatrix b b T j i • b j := by
        simpa [LinearMap.toMatrix_apply] using (b.sum_repr (T (b i))).symm
      by_cases hik : i.val < k
      · have h_sub_span :
            T (b i) ∈ Submodule.span F (b '' {r : Fin n | r.val < k}) := by
          rw [h_exp]
          refine Submodule.sum_mem _ ?_
          intro j _
          by_cases hji : j ≤ i
          · exact Submodule.smul_mem _ _
              (Submodule.subset_span ⟨j, lt_of_le_of_lt hji hik, rfl⟩)
          · have hij : i < j := lt_of_not_ge hji
            rw [h_ut j i hij, zero_smul]
            exact Submodule.zero_mem _
        have h_bi_span :
            b i ∈ Submodule.span F (b '' {r : Fin n | r.val < k}) :=
          Submodule.subset_span ⟨i, hik, rfl⟩
        simpa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using
          Submodule.sub_mem _ h_sub_span (Submodule.smul_mem _ _ h_bi_span)
      · have hi_eq : i = kf := Fin.ext (by omega)
        subst hi_eq
        have h_sub :
            (T - (LinearMap.toMatrix b b T kf kf) • LinearMap.id) (b kf) =
              ∑ j ∈ Finset.univ.erase kf, LinearMap.toMatrix b b T j kf • b j := by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
          rw [h_exp]
          have h_split := Finset.add_sum_erase Finset.univ
            (fun j => LinearMap.toMatrix b b T j kf • b j) (Finset.mem_univ kf)
          rw [← h_split]
          abel
        rw [h_sub]
        refine Submodule.sum_mem _ ?_
        intro j hj
        have hj_ne : j ≠ kf := (Finset.mem_erase.mp hj).1
        by_cases hjk : j.val < k
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjk, rfl⟩)
        · have hkj : kf < j := by
            change k < j.val
            have : j.val ≠ k := fun h => hj_ne (Fin.ext h)
            omega
          rw [h_ut j kf hkj, zero_smul]
          exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    · intro a u _ hu
      rw [map_smul]
      exact Submodule.smul_mem _ a hu

/--
Establishes that the product `(T - λ_0 I) ⋯ (T - λ_{n-1} I)` of diagonal shifts of an
upper-triangular operator equals the zero operator.
-/
theorem annihilating_polynomial_upper_triangular
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ}
    (T : V →ₗ[F] V)
    (b : Module.Basis (Fin n) F V)
    (h_ut : ∀ j k : Fin n, k < j → LinearMap.toMatrix b b T j k = 0) :
    ((List.finRange n).map
      (fun i => T - (LinearMap.toMatrix b b T i i) • LinearMap.id)).prod = 0 := by
  ext x
  have h_mem : x ∈ Submodule.span F (b '' {i : Fin n | i.val < n}) := by
    have h_univ : {i : Fin n | i.val < n} = Set.univ := by
      ext i
      simp [i.isLt]
    rw [h_univ, Set.image_univ, b.span_eq]
    trivial
  have h_zero := prod_annihilates_prefix T b h_ut n le_rfl x h_mem
  simpa using h_zero

/--
Certifies that the hypotheses of `annihilating_polynomial_upper_triangular` are
jointly satisfiable on `Fin 2 → ℝ` with a non-diagonal upper-triangular operator.
-/
lemma annihilating_polynomial_upper_triangular_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      (∀ j k : Fin 2, k < j → LinearMap.toMatrix b b T j k = 0) ∧
      LinearMap.toMatrix b b T 0 1 ≠ 0 := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![0, 3]]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin b b M
  refine ⟨T, b, ?_, ?_⟩
  · intro j k hkj
    fin_cases j <;> fin_cases k <;> simp [T, M, LinearMap.toMatrix_toLin] at hkj ⊢
  · simp [T, M, LinearMap.toMatrix_toLin]

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.annihilating_polynomial_upper_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms annihilating_polynomial_upper_triangular

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.annihilating_polynomial_upper_triangular_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms annihilating_polynomial_upper_triangular_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3
