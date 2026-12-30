/-
# Volume: Mathematics
# Chapter: Linear Analysis 1 / Module 5 / Chapter 3 - Upper-Triangular Matrices
# Target: Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix
# Markdown Proof: [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 5.44 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The condition `λ ∈ σ(T)` is expressed as `∃ v : V, v ≠ 0 ∧ T v = λ • v`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.AnnihilatingPolynomialOfUpperTriangularOperator

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3

/--
Establishes that the eigenvalues of an operator with an upper-triangular matrix
representation in a basis `b` are precisely the entries on the main diagonal.
-/
theorem determination_of_eigenvalues_upper_triangular
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ}
    (T : V →ₗ[F] V)
    (b : Basis (Fin n) F V)
    (h_ut : ∀ j k : Fin n, k < j → LinearMap.toMatrix b b T j k = 0)
    (μ : F) :
    (∃ v : V, v ≠ 0 ∧ T v = μ • v) ↔
      ∃ k : Fin n, LinearMap.toMatrix b b T k k = μ := by
  let A : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix b b T
  constructor
  · rintro ⟨v, hv_ne, hv_eig⟩
    by_contra h_none
    push_neg at h_none
    -- The shifted operator T - μ • id is upper triangular with nonzero diagonal entries.
    let S : V →ₗ[F] V := T - μ • LinearMap.id
    have hS_ut : ∀ j k : Fin n, k < j → LinearMap.toMatrix b b S j k = 0 := by
      intro j k hkj
      simp [S, map_sub, map_smul, LinearMap.toMatrix_id, Matrix.one_apply_ne (ne_of_gt hkj),
            h_ut j k hkj]
    have hS_ann := annihilating_polynomial_upper_triangular S b hS_ut
    -- Every diagonal entry of S is nonzero, so S v = 0 forces v = 0.
    have hSv : S v = 0 := by
      simp [S, hv_eig]
    -- Show by induction on k that for an upper-triangular operator with nonzero diagonal,
    -- S v = 0 implies all coordinates of v vanish.
    have h_coord_zero : ∀ d : ℕ, ∀ k : Fin n, n - k.val = d → b.repr v k = 0 := by
      intro d
      induction d with
      | zero =>
        intro k hk
        omega
      | succ d ih =>
        intro k hk
        have h_entry : b.repr (S v) k = 0 := by simp [hSv]
        have h_exp : b.repr (S v) k = ∑ j : Fin n, LinearMap.toMatrix b b S k j * b.repr v j := by
          have hv_exp : v = ∑ j : Fin n, b.repr v j • b j := (b.sum_repr v).symm
          conv_lhs => rw [hv_exp]
          simp [map_sum, map_smul, LinearMap.toMatrix_apply]
        rw [h_exp] at h_entry
        have h_single :
            ∑ j : Fin n, LinearMap.toMatrix b b S k j * b.repr v j =
              LinearMap.toMatrix b b S k k * b.repr v k := by
          refine Finset.sum_eq_single k ?_ ?_
          · intro j _ hjk
            by_cases hjk' : j < k
            · rw [hS_ut k j hjk', zero_mul]
            · have hkj : k < j := lt_of_le_of_ne (le_of_not_gt hjk') (Ne.symm hjk)
              have hj_zero : b.repr v j = 0 := ih j (by omega)
              rw [hj_zero, mul_zero]
          · intro hk_mem
            exact absurd (Finset.mem_univ k) hk_mem
        rw [h_single] at h_entry
        have h_diag_ne : LinearMap.toMatrix b b S k k ≠ 0 := by
          have h_eq : LinearMap.toMatrix b b S k k = A k k - μ := by
            simp [S, A, map_sub, map_smul, LinearMap.toMatrix_id, Matrix.one_apply_eq]
          rw [h_eq]
          exact sub_ne_zero.mpr (h_none k)
        exact (mul_eq_zero.mp h_entry).resolve_left h_diag_ne
    have hv_zero : v = 0 := by
      have : b.repr v = 0 := by
        ext k
        exact h_coord_zero (n - k.val) k rfl
      exact b.repr.injective (by simpa using this)
    exact hv_ne hv_zero
  · rintro ⟨k, hk⟩
    -- T - μ • id maps span(b_0, ..., b_k) into span(b_0, ..., b_{k-1}), so it is not injective.
    let S₁ := Submodule.span F (b '' {i : Fin n | i ≤ k})
    let S₂ := Submodule.span F (b '' {i : Fin n | i < k})
    let f : S₁ →ₗ[F] S₂ :=
      { toFun := fun x => ⟨(T - μ • LinearMap.id) x.val, by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ x.property
          · rintro _ ⟨i, hi, rfl⟩
            have h_exp : (T - μ • LinearMap.id) (b i) =
                ∑ r : Fin n, LinearMap.toMatrix b b (T - μ • LinearMap.id) r i • b r := by
              simpa [LinearMap.toMatrix_apply] using (b.sum_repr ((T - μ • LinearMap.id) (b i))).symm
            rw [h_exp]
            refine Submodule.sum_mem _ ?_
            intro r _
            by_cases hrk : r < k
            · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hrk, rfl⟩)
            · by_cases h_eq : r = k
              · subst h_eq
                by_cases hik : i = k
                · subst hik
                  have h_diag : LinearMap.toMatrix b b (T - μ • LinearMap.id) k k = 0 := by
                    simp [A, hk, map_sub, map_smul, LinearMap.toMatrix_id, Matrix.one_apply_eq]
                  rw [h_diag, zero_smul]
                  exact Submodule.zero_mem _
                · have hi_lt : i < k := lt_of_le_of_ne hi hik
                  have h_off : LinearMap.toMatrix b b (T - μ • LinearMap.id) k i = 0 := by
                    simp [map_sub, map_smul, LinearMap.toMatrix_id,
                          Matrix.one_apply_ne (ne_of_gt hi_lt), h_ut k i hi_lt]
                  rw [h_off, zero_smul]
                  exact Submodule.zero_mem _
              · have hkr : k < r := lt_of_le_of_ne (le_of_not_gt hrk) (Ne.symm h_eq)
                have hir : i < r := lt_of_le_of_lt hi hkr
                have h_off : LinearMap.toMatrix b b (T - μ • LinearMap.id) r i = 0 := by
                  simp [map_sub, map_smul, LinearMap.toMatrix_id,
                        Matrix.one_apply_ne (ne_of_gt hir), h_ut r i hir]
                rw [h_off, zero_smul]
                exact Submodule.zero_mem _
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
          · intro a u _ hu; rw [map_smul]; exact Submodule.smul_mem _ a hu⟩
        map_add' := fun x y => Subtype.ext (map_add _ _ _)
        map_smul' := fun a x => Subtype.ext (map_smul _ _ _) }
    have h_not_inj : ¬ Function.Injective f := by
      intro h_inj
      have h_le : Module.finrank F S₁ ≤ Module.finrank F S₂ :=
        LinearMap.finrank_le_finrank_of_injective h_inj
      have h_mem_S1 : b k ∈ S₁ := Submodule.subset_span ⟨k, le_rfl, rfl⟩
      have h_not_S2 : b k ∉ S₂ := by
        intro h_in
        have h_coord_zero : ∀ x ∈ S₂, b.repr x k = 0 := by
          intro x hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨i, hi, rfl⟩
            simp [Basis.repr_self, Finsupp.single_eq_of_ne (ne_of_lt hi)]
          · simp
          · intro u v _ _ hu hv; simp [map_add, hu, hv]
          · intro a u _ hu; simp [map_smul, hu]
        have := h_coord_zero (b k) h_in
        simp [Basis.repr_self] at this
      have h_lt_sub : S₂ < S₁ :=
        lt_of_le_of_ne (Submodule.span_mono (Set.image_mono fun _ h => le_of_lt h))
          (fun h_eq => h_not_S2 (h_eq ▸ h_mem_S1))
      have h_strict : Module.finrank F S₂ < Module.finrank F S₁ :=
        Submodule.finrank_lt_finrank_of_lt h_lt_sub
      omega
    have h_ker_ne : ∃ x : S₁, x ≠ 0 ∧ f x = 0 := by
      by_contra h_all
      push_neg at h_all
      apply h_not_inj
      intro x y hxy
      by_contra hne
      have h_sub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
      have h_sub_zero : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      exact h_all (x - y) h_sub_ne h_sub_zero
    rcases h_ker_ne with ⟨x, hx_ne, hfx⟩
    refine ⟨x.val, fun h0 => hx_ne (Subtype.ext h0), ?_⟩
    have h_eq : (T - μ • LinearMap.id) x.val = 0 := congr_arg Subtype.val hfx
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] using h_eq

/--
Certifies that the hypotheses of `determination_of_eigenvalues_upper_triangular` are
jointly satisfiable on `Fin 2 → ℝ` with a non-diagonal upper-triangular matrix.
-/
lemma determination_of_eigenvalues_upper_triangular_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (b : Basis (Fin 2) ℝ (Fin 2 → ℝ)) (μ : ℝ),
      (∀ j k : Fin 2, k < j → LinearMap.toMatrix b b T j k = 0) ∧
      LinearMap.toMatrix b b T 0 0 = μ ∧
      LinearMap.toMatrix b b T 0 1 ≠ 0 := by
  let b : Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![0, 3]]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin b b M
  refine ⟨T, b, 2, ?_, ?_, ?_⟩
  · intro j k hkj
    fin_cases j <;> fin_cases k <;> simp [T, M, LinearMap.toMatrix_toLin] at hkj ⊢
  · simp [T, M, LinearMap.toMatrix_toLin]
  · simp [T, M, LinearMap.toMatrix_toLin]

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.determination_of_eigenvalues_upper_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms determination_of_eigenvalues_upper_triangular

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.determination_of_eigenvalues_upper_triangular_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms determination_of_eigenvalues_upper_triangular_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3
