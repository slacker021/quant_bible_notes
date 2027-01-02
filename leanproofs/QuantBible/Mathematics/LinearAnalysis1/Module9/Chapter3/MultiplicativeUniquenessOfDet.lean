-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.UpperTriangularOrthonormalBasis

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants and Multiplicativity
# Target: Theorem: Multiplicative Uniqueness of the Matrix Determinant over ℂ
# Markdown Proof: [[Proof of Multiplicative Uniqueness of the Matrix Determinant over C]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The function `δ : Matrix (Fin n) (Fin n) ℂ → ℂ` satisfies multiplicativity
  `∀ A B, δ (A * B) = δ A * δ B` and agrees with the product of diagonal entries on
  diagonal matrices `∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k`.
  The conclusion is `∀ A : Matrix (Fin n) (Fin n) ℂ, δ A = A.det`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 3: Private Helper Lemmas

private lemma delta_one
    {n : ℕ}
    (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h_diag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k) :
    δ 1 = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ => 1) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, h_diag]
  simp

private lemma delta_unit_ne_zero
    {n : ℕ}
    (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h_mul : ∀ A B, δ (A * B) = δ A * δ B)
    (h_diag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    δ P.val ≠ 0 := by
  intro h0
  have h1 : δ P.val * δ P.inv = 1 := by
    rw [← h_mul, P.val_inv, delta_one δ h_diag]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma delta_conj
    {n : ℕ}
    (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h_mul : ∀ A B, δ (A * B) = δ A * δ B)
    (h_diag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    δ (P.inv * A * P.val) = δ A := by
  have hP : δ P.inv * δ P.val = 1 := by
    rw [← h_mul, P.inv_val, delta_one δ h_diag]
  rw [h_mul, h_mul]
  calc
    δ P.inv * δ A * δ P.val = (δ P.inv * δ P.val) * δ A := by ring
    _ = 1 * δ A := by rw [hP]
    _ = δ A := one_mul _

private lemma single_mul_single_self
    {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (Matrix.single j k (1 : ℂ)) * (Matrix.single j k (1 : ℂ)) = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro c _
  split_ifs with h1 h2
  · exact absurd (h2.1.trans h1.2.symm) hjk
  · simp
  · simp
  · simp

private lemma delta_shear
    {n : ℕ}
    (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h_mul : ∀ A B, δ (A * B) = δ A * δ B)
    (h_diag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k)
    {j k : Fin n} (hjk : j ≠ k) (c : ℂ) :
    δ (1 + c • Matrix.single j k (1 : ℂ)) = 1 := by
  have hE2 : (Matrix.single j k (1 : ℂ)) * (Matrix.single j k (1 : ℂ)) = 0 :=
    single_mul_single_self hjk
  have h_inv_one : (1 + Matrix.single j k (1 : ℂ)) * (1 - Matrix.single j k (1 : ℂ)) = 1 := by
    noncomm_ring [hE2]
  have h_inv_one' : (1 - Matrix.single j k (1 : ℂ)) * (1 + Matrix.single j k (1 : ℂ)) = 1 := by
    noncomm_ring [hE2]
  let S_unit : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨1 + Matrix.single j k 1, 1 - Matrix.single j k 1, h_inv_one, h_inv_one'⟩
  have h_conj_c : ∀ c : ℂ, c ≠ 0 →
      δ (1 + c • Matrix.single j k (1 : ℂ)) = δ (1 + Matrix.single j k (1 : ℂ)) := by
    intro c hc
    let d : Fin n → ℂ := fun m => if m = j then c else 1
    let dinv : Fin n → ℂ := fun m => if m = j then c⁻¹ else 1
    have hd_mul : Matrix.diagonal d * Matrix.diagonal dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply, d, dinv]
      split_ifs with h1 h2 <;> simp_all
    have hd_mul' : Matrix.diagonal dinv * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply, d, dinv]
      split_ifs with h1 h2 <;> simp_all
    let D0 : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
      ⟨Matrix.diagonal d, Matrix.diagonal dinv, hd_mul, hd_mul'⟩
    have h_eq : D0.inv * (1 + c • Matrix.single j k (1 : ℂ)) * D0.val =
        1 + Matrix.single j k (1 : ℂ) := by
      calc
        D0.inv * (1 + c • Matrix.single j k (1 : ℂ)) * D0.val
            = D0.inv * D0.val + D0.inv * (c • Matrix.single j k (1 : ℂ)) * D0.val := by
              rw [mul_add, add_mul, mul_one]
        _ = 1 + D0.inv * (c • Matrix.single j k (1 : ℂ)) * D0.val := by
              rw [D0.inv_val]
        _ = 1 + Matrix.single j k (1 : ℂ) := by
              congr 1
              ext a b
              simp [D0, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply, d, dinv]
              by_cases ha : a = j <;> by_cases hb : b = k
              · subst ha hb
                simp [Ne.symm hjk, hc]
              · simp [ha, hb, eq_comm]
              · simp [ha, hb, eq_comm]
              · simp [ha, hb, eq_comm]
    rw [← h_eq, delta_conj δ h_mul h_diag D0]
  have h_sq : (1 + Matrix.single j k (1 : ℂ)) * (1 + Matrix.single j k (1 : ℂ)) =
      1 + (2 : ℂ) • Matrix.single j k (1 : ℂ) := by
    rw [two_smul]
    noncomm_ring [hE2]
  have h_idem : δ (1 + Matrix.single j k (1 : ℂ)) * δ (1 + Matrix.single j k (1 : ℂ)) =
      δ (1 + Matrix.single j k (1 : ℂ)) := by
    rw [← h_mul, h_sq, h_conj_c 2 (by norm_num)]
  have h_ne : δ (1 + Matrix.single j k (1 : ℂ)) ≠ 0 := delta_unit_ne_zero δ h_mul h_diag S_unit
  have h_one : δ (1 + Matrix.single j k (1 : ℂ)) = 1 := by
    exact mul_left_cancel₀ h_ne (by simpa using h_idem)
  by_cases hc : c = 0
  · subst hc
    simp [delta_one δ h_diag]
  · rw [h_conj_c c hc, h_one]

private lemma shear_mul_apply
    {n : ℕ} {j k : Fin n} (c : ℂ) (U : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    ((1 + c • Matrix.single j k (1 : ℂ)) * U) a b =
      if a = j then U j b + c * U k b else U a b := by
  rw [add_mul, one_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h : (Matrix.single j k (1 : ℂ) * U) a b = if a = j then U k b else 0 := by
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.mul_apply, Matrix.single_apply, ite_and, true_and, if_true]
      simp [Finset.sum_ite_eq]
    · simp [Matrix.mul_apply, Matrix.single_apply, ha]
  rw [h]
  split_ifs with ha
  · subst ha; rfl
  · simp

private lemma delta_unitriangular_aux
    {n : ℕ}
    (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h_mul : ∀ A B, δ (A * B) = δ A * δ B)
    (h_diag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k) :
    ∀ (d : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
      U.BlockTriangular id →
      (∀ i, U i i = 1) →
      (∀ i j : Fin n, j.val < n - d → i < j → U i j = 0) →
      δ U = 1 := by
  intro d
  induction d with
  | zero =>
    intro U hU hdiag hzero
    have h1 : U = 1 := by
      ext i j
      rw [Matrix.one_apply]
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [ne_of_lt hij, hzero i j (by simpa using j.isLt) hij]
      · simp [hdiag i]
      · simp [ne_of_gt hij, hU hij]
    rw [h1, delta_one δ h_diag]
  | succ d ihd =>
    set k := n - (d + 1)
    by_cases hk : k < n
    · have hinner : ∀ (m : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
          U.BlockTriangular id →
          (∀ i, U i i = 1) →
          (∀ i j : Fin n, j.val < k → i < j → U i j = 0) →
          (Finset.univ.filter (fun i : Fin n => i.val < k ∧ U i ⟨k, hk⟩ ≠ 0)).card = m →
          δ U = 1 := by
        intro m
        induction m with
        | zero =>
          intro U hU hdiag hzero hcard
          apply ihd U hU hdiag
          intro i j hj hij
          have hjle : j.val ≤ k := by omega
          rcases lt_or_eq_of_le hjle with hlt | heq
          · exact hzero i j hlt hij
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext heq
            subst hjeq
            have hempty := Finset.card_eq_zero.mp hcard
            by_contra hne
            have hmem : i ∈ Finset.univ.filter (fun i : Fin n => i.val < k ∧ U i ⟨k, hk⟩ ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hne⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty _ hmem
        | succ m ihm =>
          intro U hU hdiag hzero hcard
          have hne : (Finset.univ.filter (fun i : Fin n => i.val < k ∧ U i ⟨k, hk⟩ ≠ 0)).Nonempty :=
            Finset.card_pos.mp (by omega)
          rcases hne with ⟨j, hjmem⟩
          have hjlt : j.val < k := (Finset.mem_filter.mp hjmem).2.1
          have hjne : U j ⟨k, hk⟩ ≠ 0 := (Finset.mem_filter.mp hjmem).2.2
          have hjk : j ≠ ⟨k, hk⟩ := fun h => by
            have hv := congrArg Fin.val h
            dsimp at hv
            omega
          let S : Matrix (Fin n) (Fin n) ℂ := 1 + (-U j ⟨k, hk⟩) • Matrix.single j ⟨k, hk⟩ 1
          let U' : Matrix (Fin n) (Fin n) ℂ := S * U
          have hU'_apply : ∀ a b, U' a b =
              if a = j then U j b - U j ⟨k, hk⟩ * U ⟨k, hk⟩ b else U a b := by
            intro a b
            simpa [U', S, sub_eq_add_neg] using shear_mul_apply (-U j ⟨k, hk⟩) U a b
          have hU'_tri : U'.BlockTriangular id := by
            intro a b hab
            rw [hU'_apply]
            split_ifs with ha
            · subst ha
              have hkb : (⟨k, hk⟩ : Fin n) > b := lt_trans hab hjlt
              rw [hU hab, hU hkb, mul_zero, sub_zero]
            · exact hU hab
          have hU'_diag : ∀ i, U' i i = 1 := by
            intro i
            rw [hU'_apply]
            split_ifs with hi
            · subst hi
              have hkj : (⟨k, hk⟩ : Fin n) > i := hjlt
              rw [hdiag i, hU hkj, mul_zero, sub_zero]
            · exact hdiag i
          have hU'_zero : ∀ i j' : Fin n, j'.val < k → i < j' → U' i j' = 0 := by
            intro i j' hj'lt hij'
            rw [hU'_apply]
            split_ifs with hi
            · subst hi
              have hkj' : (⟨k, hk⟩ : Fin n) > j' := hj'lt
              rw [hzero i j' hj'lt hij', hU hkj', mul_zero, sub_zero]
            · exact hzero i j' hj'lt hij'
          have hU'_set : Finset.univ.filter (fun i : Fin n => i.val < k ∧ U' i ⟨k, hk⟩ ≠ 0) =
              (Finset.univ.filter (fun i : Fin n => i.val < k ∧ U i ⟨k, hk⟩ ≠ 0)).erase j := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hU'_apply]
            by_cases hi : i = j
            · subst hi
              simp [hdiag ⟨k, hk⟩]
            · simp [hi]
          have hU'_card :
              (Finset.univ.filter (fun i : Fin n => i.val < k ∧ U' i ⟨k, hk⟩ ≠ 0)).card = m := by
            rw [hU'_set, Finset.card_erase_of_mem hjmem, hcard]
            rfl
          have hδU' : δ U' = 1 := ihm U' hU'_tri hU'_diag hU'_zero hU'_card
          have hδS : δ S = 1 := delta_shear δ h_mul h_diag hjk (-U j ⟨k, hk⟩)
          have hmul_eq : δ S * δ U = 1 := by
            rw [← h_mul]
            exact hδU'
          rwa [hδS, one_mul] at hmul_eq
      intro U hU hdiag hzero
      exact hinner _ U hU hdiag hzero rfl
    · intro U hU hdiag hzero
      apply ihd U hU hdiag
      intro i j hj hij
      exact hzero i j (by omega) hij

private lemma delta_unitriangular
    {n : ℕ}
    (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h_mul : ∀ A B, δ (A * B) = δ A * δ B)
    (h_diag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.BlockTriangular id)
    (hdiag : ∀ i, U i i = 1) :
    δ U = 1 :=
  delta_unitriangular_aux δ h_mul h_diag n U hU hdiag (fun _ _ hj _ => by simp at hj)

private lemma delta_of_not_isUnit
    {n : ℕ}
    (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h_mul : ∀ A B, δ (A * B) = δ A * δ B)
    (h_diag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ¬ IsUnit A) :
    δ A = 0 := by
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.toLin' A
  let K := LinearMap.ker f
  let R := LinearMap.range f
  obtain ⟨W, hWK⟩ := Submodule.exists_isCompl K
  obtain ⟨S, hRS⟩ := Submodule.exists_isCompl R
  have hWR : Nonempty (W ≃ₗ[ℂ] R) := by
    refine ⟨LinearEquiv.ofBijective ((f.domRestrict W).codRestrict R (fun x => ⟨x.1, rfl⟩)) ?_⟩
    constructor
    · intro x y hxy
      have hsub : f (x.1 - y.1) = 0 := by
        rw [map_sub]
        have := congrArg Subtype.val hxy
        exact sub_eq_zero.mpr this
      have hmemK : x.1 - y.1 ∈ K := hsub
      have hmemW : x.1 - y.1 ∈ W := W.sub_mem x.2 y.2
      have h0 : x.1 - y.1 = 0 := by
        have : x.1 - y.1 ∈ W ⊓ K := ⟨hmemW, hmemK⟩
        rw [hWK.symm.inf_eq_bot] at this
        exact this
      exact Subtype.ext (sub_eq_zero.mp h0)
    · intro r
      rcases r.2 with ⟨x, hx⟩
      have hdecomp := Submodule.mem_sup.mp (hWK.symm.sup_eq_top ▸ Submodule.mem_top : x ∈ W ⊔ K)
      rcases hdecomp with ⟨w, hw, k, hk, rfl⟩
      refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      change f w = r.1
      rw [← hx, map_add, LinearMap.mem_ker.mp hk, add_zero]
  obtain ⟨eWR⟩ := hWR
  have hfinrank_K_S : Module.finrank ℂ K = Module.finrank ℂ S := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W K
    rw [hWK.symm.sup_eq_top, hWK.symm.inf_eq_bot, finrank_bot, add_zero, finrank_top] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq R S
    rw [hRS.sup_eq_top, hRS.inf_eq_bot, finrank_bot, add_zero, finrank_top] at h2
    have h3 : Module.finrank ℂ W = Module.finrank ℂ R := eWR.finrank_eq
    omega
  let eKS : K ≃ₗ[ℂ] S := LinearEquiv.ofFinrankEq K S hfinrank_K_S
  let g_equiv : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    (Submodule.prodEquivOfIsCompl W K hWK.symm).symm.trans
      ((eWR.prodCongr eKS).trans (Submodule.prodEquivOfIsCompl R S hRS))
  let p_lin : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    ((Submodule.prodEquivOfIsCompl R S hRS).toLinearMap.comp
      ((LinearMap.id : R →ₗ[ℂ] R).prodMap (0 : S →ₗ[ℂ] S))).comp
      (Submodule.prodEquivOfIsCompl R S hRS).symm.toLinearMap
  have h_comp : p_lin.comp g_equiv.toLinearMap = f := by
    ext x
    have hdecomp := Submodule.mem_sup.mp (hWK.symm.sup_eq_top ▸ Submodule.mem_top : x ∈ W ⊔ K)
    rcases hdecomp with ⟨w, hw, k, hk, rfl⟩
    simp [g_equiv, p_lin, eWR, map_add, LinearMap.mem_ker.mp hk]
  let bR := Module.finBasis ℂ R
  let bS := Module.finBasis ℂ S
  let bRS := (bR.prod bS).map (Submodule.prodEquivOfIsCompl R S hRS)
  have hdim_sum : Module.finrank ℂ R + Module.finrank ℂ S = n := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq R S
    rw [hRS.sup_eq_top, hRS.inf_eq_bot, finrank_bot, add_zero, finrank_top] at h2
    simpa [Module.finrank_fin_fun] using h2.symm
  let eIdx : (Fin (Module.finrank ℂ R) ⊕ Fin (Module.finrank ℂ S)) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hdim_sum)
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := bRS.reindex eIdx
  let d : Fin n → ℂ := fun i =>
    match eIdx.symm i with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  have h_p_diag : LinearMap.toMatrix b b p_lin = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, d, bRS]
    cases hj : eIdx.symm j with
    | inl jr =>
      have h_p_bR : p_lin ((Submodule.prodEquivOfIsCompl R S hRS) (bR jr, 0)) =
          (Submodule.prodEquivOfIsCompl R S hRS) (bR jr, 0) := by
        simp [p_lin]
      simp only [hj, Module.Basis.prod_apply, Sum.elim_inl, Module.Basis.map_apply,
        Function.comp_apply, LinearMap.inl_apply]
      rw [h_p_bR]
      simp [Module.Basis.map_apply, Module.Basis.repr_self, Finsupp.single_apply,
        eIdx.symm_apply_eq, hj]
    | inr js =>
      simp only [hj, Module.Basis.prod_apply, Sum.elim_inr, Module.Basis.map_apply,
        Function.comp_apply, LinearMap.inr_apply]
      have h_p_bS : p_lin ((Submodule.prodEquivOfIsCompl R S hRS) (0, bS js)) = 0 := by
        simp [p_lin]
      rw [h_p_bS, map_zero]
      simp
  have hS_pos : 0 < Module.finrank ℂ S := by
    by_contra hle
    have hS0 : Module.finrank ℂ S = 0 := Nat.eq_zero_of_not_pos hle
    have hK0 : Module.finrank ℂ K = 0 := by omega
    have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp hK0
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hKbot
    have hdet_ne : A.det ≠ 0 := by
      intro h0
      have hnot : ¬ IsUnit A.det := by simp [h0]
      exact hA (by exact absurd (Matrix.isUnit_iff_isUnit_det A) (by simp [hnot]))
    exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet_ne))
  have h_prod_zero : ∏ i : Fin n, d i = 0 := by
    let i0 : Fin n := eIdx (Sum.inr ⟨0, hS_pos⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [d, i0])
  let P_mat : Matrix (Fin n) (Fin n) ℂ := b.toMatrix (Pi.basisFun ℂ (Fin n))
  let Q_mat : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix b
  have hPQ : P_mat * Q_mat = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun ℂ (Fin n))
  have hA_fac : A = Q_mat * Matrix.diagonal d * (P_mat * LinearMap.toMatrix' g_equiv.toLinearMap) := by
    rw [← h_p_diag]
    have h1 : Q_mat * LinearMap.toMatrix b b p_lin * P_mat = LinearMap.toMatrix' p_lin := by
      simp [Q_mat, P_mat, LinearMap.toMatrix_comp]
    calc
      A = LinearMap.toMatrix' f := by simp [f]
      _ = LinearMap.toMatrix' (p_lin.comp g_equiv.toLinearMap) := by rw [h_comp]
      _ = LinearMap.toMatrix' p_lin * LinearMap.toMatrix' g_equiv.toLinearMap :=
            LinearMap.toMatrix'_comp _ _
      _ = (Q_mat * LinearMap.toMatrix b b p_lin * P_mat) * LinearMap.toMatrix' g_equiv.toLinearMap := by
            rw [h1]
      _ = Q_mat * LinearMap.toMatrix b b p_lin * (P_mat * LinearMap.toMatrix' g_equiv.toLinearMap) := by
            rw [mul_assoc]
  rw [hA_fac, h_mul, h_mul, h_diag, h_prod_zero, mul_zero, zero_mul]

-- Zone 5: Primary Target Theorems

/--
**Theorem (Multiplicative Uniqueness of the Matrix Determinant over ℂ).**
Let `n ≥ 1` and let `δ : Matrix (Fin n) (Fin n) ℂ → ℂ` be a multiplicative function
that agrees with the product of diagonal entries on all diagonal matrices.
Then `δ A = A.det` for every `A : Matrix (Fin n) (Fin n) ℂ`.
-/
theorem multiplicative_uniqueness_of_det
    {n : ℕ}
    (_hn : 1 ≤ n)
    (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h_mul : ∀ A B, δ (A * B) = δ A * δ B)
    (h_diag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin n, d k) :
    ∀ A : Matrix (Fin n) (Fin n) ℂ, δ A = A.det := by
  intro A
  by_cases hA : IsUnit A
  · -- Invertible case: upper-triangularization over ℂ via Module 6 / Chapter 2.
    let e := EuclideanSpace.equiv (Fin n) ℂ
    let T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
      e.symm.toLinearMap.comp ((Matrix.toLin' A).comp e.toLinearMap)
    have h_dim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by
      simp
    have h_splits : (minpoly ℂ T).Splits := IsAlgClosed.splits _
    obtain ⟨b, htri⟩ :=
      (Module6.Chapter2.upper_triangular_orthonormal_basis_iff_minpoly_splits n h_dim T).mpr h_splits
    let b0 : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
      (Pi.basisFun ℂ (Fin n)).map e.symm.toLinearEquiv
    let P_mat : Matrix (Fin n) (Fin n) ℂ := b0.toMatrix b.toBasis
    let Pinv_mat : Matrix (Fin n) (Fin n) ℂ := b.toBasis.toMatrix b0
    have hPPinv : P_mat * Pinv_mat = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip b0 b.toBasis
    have hPinvP : Pinv_mat * P_mat = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip b.toBasis b0
    let P : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨P_mat, Pinv_mat, hPPinv, hPinvP⟩
    let U : Matrix (Fin n) (Fin n) ℂ := P.inv * A * P.val
    have hU_eq : U = LinearMap.toMatrix b.toBasis b.toBasis T := by
      have hA_b0 : LinearMap.toMatrix b0 b0 T = A := by
        ext i j
        simp [LinearMap.toMatrix_apply, b0, T, e, Matrix.mulVec, dotProduct]
      have hPinv_eq : Pinv_mat = LinearMap.toMatrix b0 b.toBasis LinearMap.id := by
        ext i j
        simp [Pinv_mat, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
      have hP_eq : P_mat = LinearMap.toMatrix b.toBasis b0 LinearMap.id := by
        ext i j
        simp [P_mat, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
      calc
        U = Pinv_mat * LinearMap.toMatrix b0 b0 T * P_mat := by rw [hA_b0]
        _ = LinearMap.toMatrix b0 b.toBasis LinearMap.id * LinearMap.toMatrix b0 b0 T *
              LinearMap.toMatrix b.toBasis b0 LinearMap.id := by
              rw [hPinv_eq, hP_eq]
        _ = LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.id.comp (T.comp LinearMap.id)) := by
              rw [LinearMap.toMatrix_comp b.toBasis b0 b.toBasis LinearMap.id (T.comp LinearMap.id),
                LinearMap.toMatrix_comp b.toBasis b0 b0 T LinearMap.id, mul_assoc]
        _ = LinearMap.toMatrix b.toBasis b.toBasis T := by rfl
    have hU_tri : U.BlockTriangular id := by
      rw [hU_eq]
      exact htri
    have hU_unit : IsUnit U := ((Units.isUnit P⁻¹).mul hA).mul (Units.isUnit P)
    have hU_det_eq : U.det = A.det := by
      calc
        U.det = P.inv.det * A.det * P.val.det := by simp [U, Matrix.det_mul]
        _ = (P.inv.det * P.val.det) * A.det := by ring
        _ = (P.inv * P.val).det * A.det := by rw [Matrix.det_mul]
        _ = A.det := by rw [P.inv_val, Matrix.det_one, one_mul]
    have hU_det_prod : U.det = ∏ k : Fin n, U k k :=
      Matrix.det_of_isUpperTriangular hU_tri
    have hdiag_ne : ∀ k : Fin n, U k k ≠ 0 := by
      intro k hk
      have hdet0 : U.det = 0 := by
        rw [hU_det_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) hk
      have hunit_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
      exact (isUnit_iff_ne_zero.mp hunit_det) hdet0
    let d : Fin n → ℂ := fun k => U k k
    let dinv : Fin n → ℂ := fun k => (U k k)⁻¹
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
    let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal dinv
    let Utilde : Matrix (Fin n) (Fin n) ℂ := Dinv * U
    have hDDinv : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply, d, dinv]
      split_ifs with h1 <;> simp_all
    have hU_fac : U = D * Utilde := by
      simp [Utilde, ← mul_assoc, hDDinv, one_mul]
    have hUtilde_tri : Utilde.BlockTriangular id := by
      intro i j hij
      simp [Utilde, Dinv, Matrix.diagonal_mul, hU_tri hij]
    have hUtilde_diag : ∀ k : Fin n, Utilde k k = 1 := by
      intro k
      simp [Utilde, Dinv, dinv, Matrix.diagonal_mul, hdiag_ne k]
    calc
      δ A = δ U := (delta_conj δ h_mul h_diag P A).symm
      _ = δ (D * Utilde) := by rw [hU_fac]
      _ = δ D * δ Utilde := h_mul D Utilde
      _ = (∏ k : Fin n, d k) * 1 := by
            rw [h_diag d, delta_unitriangular δ h_mul h_diag Utilde hUtilde_tri hUtilde_diag]
      _ = ∏ k : Fin n, U k k := mul_one _
      _ = U.det := hU_det_prod.symm
      _ = A.det := hU_det_eq
  · -- Non-invertible case: both sides equal 0.
    rw [delta_of_not_isUnit δ h_mul h_diag A hA]
    symm
    by_contra hdet
    exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))

-- Zone 6: Non-Vacuity Witness (n = 2, δ = Matrix.det)

/--
Explicit non-vacuity witness for `multiplicative_uniqueness_of_det`:
for `n = 2`, `δ := Matrix.det` satisfies both hypotheses and the conclusion.
-/
theorem multiplicative_uniqueness_of_det_witness :
    ∃ (δ : Matrix (Fin 2) (Fin 2) ℂ → ℂ),
      (∀ A B, δ (A * B) = δ A * δ B) ∧
      (∀ d : Fin 2 → ℂ, δ (Matrix.diagonal d) = ∏ k : Fin 2, d k) ∧
      (∀ A, δ A = A.det) :=
  ⟨Matrix.det, Matrix.det_mul, fun _ => Matrix.det_diagonal, fun _ => rfl⟩

-- Zone 7: Axiom Audit

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.multiplicative_uniqueness_of_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms multiplicative_uniqueness_of_det

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
