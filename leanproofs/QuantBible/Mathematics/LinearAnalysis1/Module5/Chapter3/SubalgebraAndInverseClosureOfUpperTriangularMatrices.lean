/-
# Volume: Mathematics
# Chapter: Linear Analysis 1 / Module 5 / Chapter 3 - Upper-Triangular Matrices
# Target: Proposition: Subalgebra and Inverse Closure of Upper-Triangular Matrices
# Markdown Proof: [[Proof of Subalgebra and Inverse Closure of Upper-Triangular Matrices]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5C (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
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
Establishes that upper-triangular matrices are closed under scalar multiplication, addition,
and matrix multiplication, with each operation acting entrywise on the main diagonal.
-/
theorem subalgebra_closure_upper_triangular
    {F : Type*} [Field F]
    {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F)
    (c : F)
    (hA : ∀ j k : Fin n, k < j → A j k = 0)
    (hB : ∀ j k : Fin n, k < j → B j k = 0) :
    ((∀ j k : Fin n, k < j → (c • A) j k = 0) ∧
      (∀ k : Fin n, (c • A) k k = c * A k k)) ∧
    ((∀ j k : Fin n, k < j → (A + B) j k = 0) ∧
      (∀ k : Fin n, (A + B) k k = A k k + B k k)) ∧
    ((∀ j k : Fin n, k < j → (A * B) j k = 0) ∧
      (∀ k : Fin n, (A * B) k k = A k k * B k k)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro j k hkj
    simp [hA j k hkj]
  · intro k
    simp
  · intro j k hkj
    simp [hA j k hkj, hB j k hkj]
  · intro k
    simp
  · intro j k hkj
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero ?_
    intro r _
    by_cases hkr : k < r
    · rw [hB r k hkr, mul_zero]
    · have hrj : r < j := lt_of_le_of_lt (le_of_not_gt hkr) hkj
      rw [hA j r hrj, zero_mul]
  · intro k
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_single k ?_ ?_
    · intro r _ hrk
      by_cases hkr : k < r
      · rw [hB r k hkr, mul_zero]
      · have hrk' : r < k := lt_of_le_of_ne (le_of_not_gt hkr) hrk
        rw [hA k r hrk', zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk

/--
Establishes that for an invertible operator with upper-triangular matrix representation
in a basis `b`, every diagonal entry is nonzero and the inverse operator has an
upper-triangular matrix representation with inverted diagonal entries.
-/
theorem inverse_closure_upper_triangular
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ}
    (T : V ≃ₗ[F] V)
    (b : Module.Basis (Fin n) F V)
    (h_ut : ∀ j k : Fin n, k < j → LinearMap.toMatrix b b T.toLinearMap j k = 0) :
    (∀ k : Fin n, LinearMap.toMatrix b b T.toLinearMap k k ≠ 0) ∧
    (∀ j k : Fin n, k < j → LinearMap.toMatrix b b T.symm.toLinearMap j k = 0) ∧
    (∀ k : Fin n, LinearMap.toMatrix b b T.symm.toLinearMap k k =
      (LinearMap.toMatrix b b T.toLinearMap k k)⁻¹) := by
  let A : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix b b T.toLinearMap
  let B : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix b b T.symm.toLinearMap
  have hAB : A * B = 1 := by
    have hcomp : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    calc
      A * B = LinearMap.toMatrix b b (T.toLinearMap.comp T.symm.toLinearMap) := by
        symm
        exact LinearMap.toMatrix_comp b b b T.toLinearMap T.symm.toLinearMap
      _ = LinearMap.toMatrix b b LinearMap.id := by rw [hcomp]
      _ = 1 := LinearMap.toMatrix_id b
  have h_inv_ut : ∀ j k : Fin n, k < j → B j k = 0 := by
    intro j k hkj
    -- Induct on j descending from n - 1 down to k + 1.
    have h_aux : ∀ d : ℕ, ∀ j' : Fin n, k < j' → n - j'.val = d → B j' k = 0 := by
      intro d
      induction d with
      | zero =>
        intro j' _ hd
        omega
      | succ d ih =>
        intro j' hkj' hd
        have h_entry : (A * B) j' k = 0 := by
          rw [hAB]
          exact Matrix.one_apply_ne (ne_of_gt hkj')
        simp only [Matrix.mul_apply] at h_entry
        have h_diag_ne : A j' j' ≠ 0 := by
          intro h_zero
          -- If A j' j' = 0, T maps span(b_0, ..., b_{j'}) into span(b_0, ..., b_{j'-1}),
          -- contradicting injectivity of T.
          have h_span_map :
              ∀ x ∈ Submodule.span F (b '' {i : Fin n | i ≤ j'}),
                T x ∈ Submodule.span F (b '' {i : Fin n | i < j'}) := by
            intro x hx
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
            · rintro _ ⟨i, hi, rfl⟩
              have h_exp : T (b i) = ∑ r : Fin n, A r i • b r := by
                simpa [A, LinearMap.toMatrix_apply] using (b.sum_repr (T (b i))).symm
              rw [h_exp]
              refine Submodule.sum_mem _ ?_
              intro r _
              by_cases hrj : r < j'
              · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hrj, rfl⟩)
              · by_cases h_eq : r = j'
                · subst h_eq
                  by_cases hij : i = j'
                  · subst hij
                    rw [h_zero, zero_smul]
                    exact Submodule.zero_mem _
                  · have hi_lt : i < j' := lt_of_le_of_ne hi hij
                    rw [h_ut j' i hi_lt, zero_smul]
                    exact Submodule.zero_mem _
                · have hjr : j' < r := lt_of_le_of_ne (le_of_not_gt hrj) (Ne.symm h_eq)
                  have hir : i < r := lt_of_le_of_lt hi hjr
                  rw [h_ut r i hir, zero_smul]
                  exact Submodule.zero_mem _
            · rw [map_zero]; exact Submodule.zero_mem _
            · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
            · intro a u _ hu; rw [map_smul]; exact Submodule.smul_mem _ a hu
          -- Compare finrank of domain and codomain using injectivity of T.
          let S₁ := Submodule.span F (b '' {i : Fin n | i ≤ j'})
          let S₂ := Submodule.span F (b '' {i : Fin n | i < j'})
          have h_le : Module.finrank F S₁ ≤ Module.finrank F S₂ := by
            have h_map_le : Submodule.map T.toLinearMap S₁ ≤ S₂ := by
              rintro _ ⟨x, hx, rfl⟩
              exact h_span_map x hx
            calc
              Module.finrank F S₁ = Module.finrank F (Submodule.map T.toLinearMap S₁) :=
                (LinearMap.finrank_map_eq_of_injective T.injective S₁).symm
              _ ≤ Module.finrank F S₂ := Submodule.finrank_mono h_map_le
          have h_strict : Module.finrank F S₂ < Module.finrank F S₁ := by
            have h_mem_S1 : b j' ∈ S₁ := Submodule.subset_span ⟨j', le_rfl, rfl⟩
            have h_not_S2 : b j' ∉ S₂ := by
              intro h_in
              have h_coord_zero : ∀ x ∈ S₂, b.repr x j' = 0 := by
                intro x hx
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
                · rintro _ ⟨i, hi, rfl⟩
                  simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (ne_of_lt hi)]
                · simp
                · intro u v _ _ hu hv; simp [map_add, hu, hv]
                · intro a u _ hu; simp [map_smul, hu]
              have := h_coord_zero (b j') h_in
              simp [Module.Basis.repr_self] at this
            have h_lt_sub : S₂ < S₁ :=
              lt_of_le_of_ne (Submodule.span_mono (Set.image_mono fun _ h => le_of_lt h))
                (fun h_eq => h_not_S2 (h_eq ▸ h_mem_S1))
            exact Submodule.finrank_lt_finrank_of_lt h_lt_sub
          omega
        have h_single : ∑ r : Fin n, A j' r * B r k = A j' j' * B j' k := by
          refine Finset.sum_eq_single j' ?_ ?_
          · intro r _ hrj
            by_cases hrj' : r < j'
            · rw [h_ut j' r hrj', zero_mul]
            · have hjr : j' < r := lt_of_le_of_ne (le_of_not_gt hrj') (Ne.symm hrj)
              have h_rec : B r k = 0 := ih (n - r.val) r (lt_trans hkj' hjr) rfl |> fun h => h
              exact by rw [h_rec, mul_zero]
          · intro hj
            exact absurd (Finset.mem_univ j') hj
        rw [h_single] at h_entry
        exact (mul_eq_zero.mp h_entry).resolve_left h_diag_ne
    exact h_aux (n - j.val) j hkj rfl
  have h_diag_ne : ∀ k : Fin n, A k k ≠ 0 := by
    intro k
    have h_entry : (A * B) k k = 1 := by
      rw [hAB]
      exact Matrix.one_apply_eq k
    have h_single : (A * B) k k = A k k * B k k := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_single k ?_ ?_
      · intro r _ hrk
        by_cases hkr : k < r
        · rw [h_inv_ut r k hkr, mul_zero]
        · have hrk' : r < k := lt_of_le_of_ne (le_of_not_gt hkr) hrk
          rw [h_ut k r hrk', zero_mul]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h_single] at h_entry
    intro h0
    rw [h0, zero_mul] at h_entry
    norm_num at h_entry
  have h_diag_inv : ∀ k : Fin n, B k k = (A k k)⁻¹ := by
    intro k
    have h_entry : (A * B) k k = 1 := by
      rw [hAB]
      exact Matrix.one_apply_eq k
    have h_single : (A * B) k k = A k k * B k k := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_single k ?_ ?_
      · intro r _ hrk
        by_cases hkr : k < r
        · rw [h_inv_ut r k hkr, mul_zero]
        · have hrk' : r < k := lt_of_le_of_ne (le_of_not_gt hkr) hrk
          rw [h_ut k r hrk', zero_mul]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h_single] at h_entry
    exact eq_inv_of_mul_eq_one_right h_entry
  exact ⟨h_diag_ne, h_inv_ut, h_diag_inv⟩

/--
Certifies that the hypotheses of `subalgebra_closure_upper_triangular` are jointly
satisfiable by two non-diagonal upper-triangular matrices over `ℝ`.
-/
lemma subalgebra_closure_upper_triangular_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ),
      (∀ j k : Fin 2, k < j → A j k = 0) ∧
      (∀ j k : Fin 2, k < j → B j k = 0) ∧
      A 0 1 ≠ 0 ∧ c ≠ 0 := by
  refine ⟨![![2, 1], ![0, 3]], ![![4, 5], ![0, 6]], 2, ?_, ?_, ?_, ?_⟩
  · intro j k hkj; fin_cases j <;> fin_cases k <;> simp at hkj ⊢
  · intro j k hkj; fin_cases j <;> fin_cases k <;> simp at hkj ⊢
  · norm_num
  · norm_num

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.subalgebra_closure_upper_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subalgebra_closure_upper_triangular

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.inverse_closure_upper_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inverse_closure_upper_triangular

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.subalgebra_closure_upper_triangular_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subalgebra_closure_upper_triangular_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3
