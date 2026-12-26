import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces, Chapter 1
# Target: Lemma: Linear Dependence Lemma
# Markdown Proof: [[Proof of the Linear Dependence Lemma]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Lemma 2.19
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: The theorem generalizes the scalar field from ℝ or ℂ to an arbitrary
  field `𝕜` and indexes the finite list `v_1, ..., v_m` with `0`-based `Fin m`. Every premise
  mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field 𝕜]`, `[AddCommGroup V]`, `[Module 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter1

open scoped BigOperators

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a finite linear combination of vectors whose indices satisfy `j < k`
belongs to the span of `{v j | j < k}`.
-/
private lemma linear_comb_mem_span_lt
    {𝕜 V : Type*}
    [Field 𝕜]
    [AddCommGroup V]
    [Module 𝕜 V]
    {m : ℕ}
    (v : Fin m → V)
    (k : Fin m)
    (c : Fin m → 𝕜) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin m => j < k), c j • v j) ∈
      Submodule.span 𝕜 (v '' {j : Fin m | j < k}) := by
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj_lt : j < k := (Finset.mem_filter.mp hj).2
  exact Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, hj_lt, rfl⟩)

-- Zone 5: Primary Target Theorem
/--
For any linearly dependent finite list `v : Fin m → V` over a field `𝕜`, there exists an index
`k : Fin m` such that `v k` lies in the span of the preceding vectors `{v j | j < k}` and
removing `v k` preserves the span of the list.
-/
theorem linear_dependence_lemma
    {𝕜 V : Type*}
    [Field 𝕜]
    [AddCommGroup V]
    [Module 𝕜 V]
    {m : ℕ}
    (v : Fin m → V)
    (h_dep : ¬ LinearIndependent 𝕜 v) :
    ∃ k : Fin m,
      v k ∈ Submodule.span 𝕜 (v '' {j : Fin m | j < k}) ∧
      Submodule.span 𝕜 (v '' {j : Fin m | j ≠ k}) = Submodule.span 𝕜 (Set.range v) := by
  classical
  -- Milestone 1: Extract a nontrivial linear relation `∑ j, a j • v j = 0`.
  obtain ⟨a, h_sum_zero, ⟨j₀, hj₀_ne⟩⟩ := Fintype.not_linearIndependent_iff.mp h_dep
  -- Milestone 2: Select the largest index `k` with nonzero coefficient `a k ≠ 0`.
  let K : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => a j ≠ 0)
  have hK_nonempty : K.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ne⟩⟩
  let k : Fin m := K.max' hK_nonempty
  have hk_mem : k ∈ K := Finset.max'_mem K hK_nonempty
  have hk_ne : a k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have h_gt_zero : ∀ j : Fin m, k < j → a j = 0 := by
    intro j hj_gt
    by_contra hj_ne
    have hj_mem : j ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
    have hj_le : j ≤ k := Finset.le_max' K j hj_mem
    exact not_lt_of_ge hj_le hj_gt
  -- Milestone 3: Eliminate terms with `j > k` and isolate `a k • v k`.
  have h_trunc_zero :
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k), a j • v j) = 0 := by
    have h_eq :
        (∑ j : Fin m, a j • v j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k), a j • v j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j _ hj_not_le
      have hj_gt : k < j :=
        lt_of_not_ge (fun h => hj_not_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      rw [h_gt_zero j hj_gt, zero_smul]
    exact h_eq.symm.trans h_sum_zero
  have h_split :
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j < k), a j • v j) + a k • v k = 0 := by
    have h_insert :
        Finset.univ.filter (fun j : Fin m => j ≤ k) =
          insert k (Finset.univ.filter (fun j : Fin m => j < k)) := by
      ext j
      simp [le_iff_lt_or_eq, or_comm]
    have hk_not_mem : k ∉ Finset.univ.filter (fun j : Fin m => j < k) := by
      simp
    rw [h_insert, Finset.sum_insert hk_not_mem, add_comm] at h_trunc_zero
    exact h_trunc_zero
  have h_ak_vk :
      a k • v k = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < k), (-a j) • v j := by
    have h_neg :
        a k • v k = - (∑ j ∈ Finset.univ.filter (fun j : Fin m => j < k), a j • v j) :=
      eq_neg_of_add_eq_zero_right h_split
    rw [h_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_smul]
  -- Milestone 4: Divide by `a k ≠ 0` to place `v k` in the span of preceding vectors.
  have h_vk_eq :
      v k = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < k), (-(a j / a k)) • v j := by
    calc
      v k = (a k)⁻¹ • (a k • v k) := by
        rw [smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
      _ = (a k)⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < k), (-a j) • v j := by
        rw [h_ak_vk]
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < k), (-(a j / a k)) • v j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1
        rw [mul_neg, div_eq_inv_mul]
  have h_vk_mem : v k ∈ Submodule.span 𝕜 (v '' {j : Fin m | j < k}) := by
    rw [h_vk_eq]
    exact linear_comb_mem_span_lt v k (fun j => -(a j / a k))
  -- Milestone 5: Show removing `v k` preserves the span.
  have h_span_eq :
      Submodule.span 𝕜 (v '' {j : Fin m | j ≠ k}) = Submodule.span 𝕜 (Set.range v) := by
    apply le_antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      by_cases hjk : j = k
      · rw [hjk]
        have h_sub : v '' {i : Fin m | i < k} ⊆ v '' {i : Fin m | i ≠ k} := by
          rintro _ ⟨i, hi_lt, rfl⟩
          exact ⟨i, ne_of_lt hi_lt, rfl⟩
        exact Submodule.span_mono h_sub h_vk_mem
      · exact Submodule.subset_span ⟨j, hjk, rfl⟩
  exact ⟨k, h_vk_mem, h_span_eq⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `linear_dependence_lemma` are jointly satisfiable
by the explicit non-degenerate list `![(1, 0), (2, 0), (0, 1)]` in `ℝ × ℝ`.
-/
lemma linear_dependence_lemma_witness :
    ∃ (v : Fin 3 → ℝ × ℝ),
      ¬ LinearIndependent ℝ v ∧
      (Set.range v).Nonempty ∧
      v 0 ≠ v 2 := by
  let v : Fin 3 → ℝ × ℝ := fun
    | ⟨0, _⟩ => (1, 0)
    | ⟨1, _⟩ => (2, 0)
    | ⟨2, _⟩ => (0, 1)
  let c : Fin 3 → ℝ := fun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => -1
    | ⟨2, _⟩ => 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro h_ind
    have h_rel : ∑ j : Fin 3, c j • v j = 0 := by
      simp [Fin.sum_univ_succ, c, v]
    have h_zero := Fintype.linearIndependent_iff.mp h_ind c h_rel 0
    norm_num [c] at h_zero
  · exact ⟨v 0, 0, rfl⟩
  · intro h_eq
    have h_fst := congr_arg Prod.fst h_eq
    norm_num [v] at h_fst

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.linear_dependence_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_dependence_lemma

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.linear_dependence_lemma_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_dependence_lemma_witness

end QuantBible.LinearAnalysis1.Module2.Chapter1
